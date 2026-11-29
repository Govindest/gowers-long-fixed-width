"""Independent checker for the positive-hint (reverse unit propagation) LRAT fragment."""

def check_rup(original, proof_file):
    active = {index: tuple(dict.fromkeys(clause))
              for index, clause in enumerate(original, start=1)}
    learned = 0
    last_id = len(active)
    with proof_file.open() as proof:
        for line_number, line in enumerate(proof, start=1):
            tokens = line.split()
            if not tokens or tokens[0] == 'c':
                continue
            index = int(tokens[0])
            if tokens[1] == 'd':
                deleted = tuple(map(int, tokens[2:]))
                if not deleted or deleted[-1] != 0:
                    raise ValueError(f'Incomplete LRAT deletion at line {line_number}')
                for entry in deleted[:-1]:
                    if entry <= 0:
                        raise ValueError(f'Incorrect LRAT deletion at line {line_number}')
                    active.pop(entry, None)
                continue
            raw = tuple(map(int, tokens[1:]))
            separation = raw.index(0)
            clause = tuple(dict.fromkeys(raw[:separation]))
            hints = raw[separation + 1:]
            if index <= last_id or not hints or hints[-1] != 0:
                raise ValueError(f'Non-increasing clause number or missing hints at line {line_number}')
            if any(hint <= 0 or hint not in active for hint in hints[:-1]):
                raise ValueError(f'Unsupported LRAT hint at line {line_number}')
            refuted = set(clause)
            conflict = any(-literal in refuted for literal in refuted)
            for hint in hints[:-1]:
                if conflict:
                    break
                reason = active[hint]
                unassigned = [literal for literal in reason if literal not in refuted]
                if any(-literal in refuted for literal in unassigned) or len(unassigned) > 1:
                    raise ValueError(f'Non-unit hint {hint} at LRAT line {line_number}')
                if unassigned:
                    refuted.add(-unassigned[0])
                else:
                    conflict = True
            if not conflict:
                raise ValueError(f'No unit contradiction at LRAT line {line_number}')
            if not clause:
                return learned + 1
            active[index] = clause
            learned += 1
            last_id = index
    raise ValueError('Proof has no derived empty clause')
