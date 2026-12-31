"""Exact bf16 helpers in numpy (float64 arrays hold the exact values)."""
import numpy as np


def to_bf16(x):
    """round float64 values to float32 and then to bf16 (round to nearest, ties to even), as torch's .to(float32).to(bfloat16)"""
    x32 = np.asarray(x, dtype=np.float64).astype(np.float32)
    b = x32.view(np.uint32).astype(np.uint64)
    b = (b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000
    return b.astype(np.uint32).view(np.float32).astype(np.float64)


def is_bf16(x):
    x = np.asarray(x, dtype=np.float64)
    return bool(np.array_equal(to_bf16(x), x))


def bits(x):
    """bf16-exact float64 values -> bf16 bit patterns (0..65535)"""
    x = np.asarray(x, dtype=np.float64)
    assert is_bf16(x), 'not bf16-exact'
    return (x.astype(np.float32).view(np.uint32) >> 16).astype(np.int64)


def from_bits(b):
    b = np.asarray(b, dtype=np.uint32)
    return (b << 16).view(np.float32).astype(np.float64)


def round_info(x):
    """exact float64 values -> (nearest bf16 value with ties to even, relative distance to the nearest rounding boundary)"""
    x = np.asarray(x, dtype=np.float64)
    ax = np.abs(x)
    nz = ax > 0
    safe = np.where(nz, ax, 1.0)
    e = np.floor(np.log2(safe))
    ulp = np.power(2.0, e - 7)
    fr = ax / ulp
    rnd = np.sign(x) * np.round(fr) * ulp
    dist = np.where(nz, np.abs(fr - np.floor(fr) - 0.5) * ulp / safe, np.inf)
    return rnd, dist


def pow2_floor(x):
    return 2.0 ** np.floor(np.log2(x))
