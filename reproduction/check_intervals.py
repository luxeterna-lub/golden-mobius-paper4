"""Check that invalid endpoints are rejected even with optimization enabled."""
from certify import I

try:
    I(1, 0)
except ArithmeticError:
    print("PASS inverted interval rejected")
else:
    raise ArithmeticError("inverted interval accepted")
