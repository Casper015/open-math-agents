# Left to Solve research updates, 2 December 2026

The current Erdős 1052 result classifies the numbers with at most four distinct residual prime factors. The full finiteness question is open. [Four-prime proof and verification](erdos-1052/ResidualFour.md) · [Earlier results](erdos-1052/Findings.md)

Run the exact-arithmetic checks from this directory with Python 3:

```sh
python3 erdos-1052/verify_residual_three.py
python3 erdos-1052/verify_residual_four.py
```

The research documents identify the mathematical hypotheses and which theorems passed the pinned Lean kernel. The complete four-prime classification has a written proof and independently reproduced finite arithmetic. Its full formalization remains open. The 139-branch proof and the three earlier project submissions also appear here for reference.

The explorations directory preserves supporting calculations, independent audits, and in-progress Lean sources. Individual verification status is given in the corresponding notes. The 139 supplier-chain split has a separate, module-by-module verification driver. The other problems directory and the arXiv and Erdős 827 materials record progress on previously taken tasks.
