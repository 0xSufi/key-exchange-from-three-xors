# A small run of the spectral attack

The function's outputs are not exponentially hard to tell from random bits. Each output agrees with the XOR of its
first three positions with probability 3/4, and the known attacks use this. [`kikuchi.py`](kikuchi.py) runs the
simplest spectral one, the Kikuchi method, at toy size. It builds a matrix from the outputs and takes its largest
eigenvalue as a test. A higher level means a larger matrix and a stronger test.

    python3 kikuchi.py n exponent level graphs trials [seed]

It needs numpy and scipy. For each of `graphs` random choices of positions it compares `trials` outputs of the
function with `trials` uniform strings, and reports how often the function's eigenvalue is the larger of a pair
(AUC: 0.5 is no better than a guess, 1 is a perfect test).

With *n* = 60, 6 graphs, 30 trials and seed 1:

| Outputs | Level 2 | Level 3 |
|:-|:-|:-|
| *n*<sup>1.4</sup> = 309 | 0.57 | 0.70 |
| *n*<sup>1.5</sup> = 465 | 0.80 | 0.82 |
| *n*<sup>1.7</sup> = 1054 | 0.96 | |

An earlier run at level 4 with *n*<sup>1.4</sup> outputs, 3 graphs and 14 trials gave about 0.79.

So the test gets better with more outputs and with a higher level, as the theory says. At *n*<sup>1.4</sup> the level
has to grow like *n*<sup>0.2</sup>, which is where the running time of about exp(*n*<sup>0.2</sup>) comes from.

This is an illustration and not a measurement of security. *n* = 60 is far too small to show an asymptotic rate, the
matrix is the plainest one, and telling outputs from random is an easier task than inverting the function.
