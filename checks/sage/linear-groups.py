"""Exact finite-group checks for the examples in section 92.

These computations establish only the stated finite examples, not the
general bound or classification theorem for complex linear groups.
"""

from sage.all import GL, MathieuGroup, PSL, SL, libgap
from sage.env import SAGE_VERSION


mathieu = MathieuGroup(11)
assert mathieu.order() == 7920 == 11 * 10 * 9 * 8
assert GL(2, 3).order() == 48
assert 7920 % 48 == 0 and 7912 % 48 != 0

binary_icosahedral = SL(2, 5).as_permutation_group()
sylow_five = binary_icosahedral.sylow_subgroup(5)
assert binary_icosahedral.order() == 120
assert binary_icosahedral.center().order() == 2
assert not sylow_five.is_normal(binary_icosahedral)
assert PSL(2, 5).order() == 60

characters = libgap.Irr(libgap(binary_icosahedral))
faithful_degrees = [
    int(libgap.DegreeOfCharacter(character))
    for character in characters
    if int(libgap.Size(libgap.KernelOfCharacter(character))) == 1
]
assert 2 in faithful_degrees

print(f"SageMath {SAGE_VERSION}: M11 has order 7920.")
print("SL(2,5): order 120, center order 2, Sylow 5-subgroup not normal,")
print(f"faithful complex irreducible degrees {faithful_degrees}.")
print("PSL(2,5) has order 60.")
