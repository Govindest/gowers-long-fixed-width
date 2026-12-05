# Palomar verification of gowers-long-fixed-width

This package compares the exact width-three equality. It uses the published Gowers–Long and Loh framework and includes the exact problem definitions and necessary lemmas excerpted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with its Apache-2.0 notice retained. OpenAI Codex and specialized research agents contributed proof development, Lean formalization, computation and verification.

Govind Ramanan directed and coordinated the AI-assisted research and verification and is the responsible maintainer of this Lean package. The AI proof and implementation contributions are credited above. The project metadata records human responsibility and publication credit.

This snapshot contains the published proof ported to explicit Lean modules and a pair of Comparator wrappers. The `Challenge` module intentionally leaves the theorem open for comparison. The corresponding `Solution` proves it.

The original Lean code in this snapshot is supplied under Apache-2.0. Third-party dependencies remain subject to their own licenses. The original repository and prior attribution are preserved.

[Source and attribution](https://github.com/Govindest/gowers-long-fixed-width/tree/94ca0bebe2c7e09ec76bb504218283cfc4a7edc1)
