/* Scan for five points on at most nine coordinate vertices.
 * Input is produced by audit_tripod_companion.py --emit-corpus.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef struct {
    uint32_t x, y, z;
} Point;

static inline Point merge(Point a, Point b) {
    return (Point){a.x | b.x, a.y | b.y, a.z | b.z};
}

static inline int ranks(Point a) {
    return __builtin_popcount(a.x) + __builtin_popcount(a.y)
         + __builtin_popcount(a.z);
}

static bool forbidden_five(const Point *points, int length) {
    for (int a = 0; a < length - 4; ++a) {
        for (int b = a + 1; b < length - 3; ++b) {
            Point ab = merge(points[a], points[b]);
            for (int c = b + 1; c < length - 2; ++c) {
                Point abc = merge(ab, points[c]);
                if (ranks(abc) > 9) continue;
                for (int d = c + 1; d < length - 1; ++d) {
                    Point abcd = merge(abc, points[d]);
                    if (ranks(abcd) > 9) continue;
                    for (int e = d + 1; e < length; ++e) {
                        if (ranks(merge(abcd, points[e])) <= 9) return true;
                    }
                }
            }
        }
    }
    return false;
}

int main(void) {
    int index, size, length;
    int rows = 0, survivors = 0, fields;
    while ((fields = scanf("%d%d%d", &index, &size, &length)) == 3) {
        Point points[200];
        if (size < 1 || size > 32 || length < 1 || length > 200) return 1;
        for (int i = 0; i < length; ++i) {
            unsigned x, y, z;
            if (scanf("%u%u%u", &x, &y, &z) != 3 ||
                x >= (unsigned)size || y >= (unsigned)size || z >= (unsigned)size) return 1;
            points[i] = (Point){UINT32_C(1) << x, UINT32_C(1) << y, UINT32_C(1) << z};
        }
        ++rows;
        if (!forbidden_five(points, length)) {
            ++survivors;
            printf("Survivor: block %d, side %d, %d points\n", index, size, length);
        }
    }
    if (fields != EOF) return 1;
    printf("Screened %d complete grids, %d survivor(s)\n", rows, survivors);
    return 0;
}
