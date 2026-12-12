/* SPDX-License-Identifier: MIT
 * Standalone sanitizer exercise. No Python runtime or dynamic loading.
 */
#include "geodesic_relax.h"
#include <math.h>
#include <stdint.h>

int main(void) {
    double W[] = {1, 0, 0, 1, 0, 0}, b[] = {0, 0, 0};
    Fisher f = {2, 3, W, b, 0.01};
    double loop[] = {0, 0, 0.1, 0, 0.1, 0.1, 0, 0.1, 0, 0};
    double v[] = {0.01, 0};
    if (ladder(&f, 4, loop, v) || !(v[1] > 1e-6 && v[1] < 1e-5)) return 1;
    double path[] = {-0.6, -1, 0, 0, 0.8, 0.9};
    if (relax(&f, 2, path, 6) || !isfinite(path[2]) || path[2] == 0) return 2;
    if (!relax(&f, SIZE_MAX, path, 6) || !ladder(&f, 0, loop, v)) return 3;
    double G[2*MAX_DIM*MAX_DIM] = {0}, grad[MAX_DIM] = {0}, u[MAX_DIM];
    if (!direction(2, MAX_DIM, G, grad, u)) return 4;
    for (size_t i = 0; i < MAX_DIM; ++i) {
        G[i*MAX_DIM+i] = 1;
        G[(i+MAX_DIM)*MAX_DIM+i] = 1;
        grad[i] = i;
    }
    if (direction(2, MAX_DIM, G, grad, u)) return 5;
    for (size_t i = 0; i < MAX_DIM; ++i)
        if (!(fabs(u[i] + grad[i]/2) < 1e-12)) return 6;
    return 0;
}
