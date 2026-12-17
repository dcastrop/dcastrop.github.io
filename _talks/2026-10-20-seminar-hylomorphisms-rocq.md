---
layout: slide
title: Program Calculation with Hylomorphisms in Rocq
venue: Seminar
upcoming: true # shown as "Upcoming: <date>"; remove once given
date: 2026-12-11
author: David Castro-Perez
description: 
# Shown on /talks/ as a collapsible [abstract]; Markdown, one paragraph per
# blank-line-separated block. Keep it here, not in the body (the slide
# layout renders the body as reveal.js slides).
abstract: |
  Recursion schemes such as hylomorphisms come with laws for calculating efficient programs from clear specifications. Mechanising these laws in a proof assistant often requires axioms, such as function extensionality, or produces extracted code that is far from idiomatic. I will present our axiom-free Rocq library of hylomorphisms, based on joint work with Marco Paviotti and Michael Vollmer (ITP 2025), and the extensions I have added since. In our library, a calculation is an ordinary Rocq proof that builds the program one law at a time. Examples of calculations include fusing away intermediate data structures, replacing exponential recomputation with dynamic programming over arrays, and Bird's classic derivation of the linear-time maximum segment sum from a cubic specification. The calculations also remove the run-time overhead of the library's generic definitions, such as dictionaries and closures, so the programs extract to idiomatic OCaml.
comments: true
latex: 'tex/2026-hylos-seminar'
sources: 'tex/2026-hylos-seminar'
tags:
  - rocq
  - hylomorphisms
  - program calculation
  - code extraction
---
