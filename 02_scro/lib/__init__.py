"""SCRO typed infrastructure for the GNS finite-dimensional certificate project.

Self-contained GNS SCRO layout:
``typed`` (transport-agnostic JSON/gate/client primitives), ``interface``
(canonical singleton loading + flat-call transport), ``ledger`` (requirement
ledger + op specs), ``selftest`` (deterministic fixture-builder registry),
``latent`` (certificate records + Lean obligation export) and ``analysis``
(evidence verdicts and digests).
"""
