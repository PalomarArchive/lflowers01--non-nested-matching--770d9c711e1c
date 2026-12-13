/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Lucas Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import NonNestedMatching.Defs
public import NonNestedMatching.Foundations
public import NonNestedMatching.Lifting
public import NonNestedMatching.Obstruction
public import NonNestedMatching.CertEngine
public import NonNestedMatching.CertData
public import NonNestedMatching.SmallCerts
public import NonNestedMatching.OffDiagonal

/-!
# Library umbrella for `NonNestedMatching` helper modules

Re-exports the eight proof submodules (`NonNestedMatching/*.lean`) imported by `Solution.lean`;
`NonNestedMatching/Defs.lean` carries the shared definitions adapted from upstream
`FormalConjectures/Arxiv/2511.02892/NonNestedMatching.lean` at commit
`e9d6584f46a23a9b04d3a5ad09071b6b5cc9f322`.
-/
