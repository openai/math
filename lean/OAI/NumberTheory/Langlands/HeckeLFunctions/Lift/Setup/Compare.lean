module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.MakeComparison

/-! # Comparison of lift extensions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms

variable {k : Type} [Field k] [Points k]
  {D D' D'' : Display k} {P P' P'' : Type}
  [AddCommGroup P] [Module ℝ P] [Lattice P]
  [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  [AddCommGroup P''] [Module ℝ P''] [Lattice P'']
  {U : Setup D P} {V : Setup D' P'} {W : Setup D'' P''}
  {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}

variable (h : U.Compare V F φ)

/-- Tensor coefficient morphism. -/
abbrev t : VMor F U.ts V.ts := decMor _ h.mapping

/-- Tropical coefficient morphism. -/
abbrev d : VMor F U.ds V.ds := decMor _ h.mapping

variable [U.Good] [V.Good] {X : D'.Test} {p : P}

lemma row {s r} (a : U.ord.Transports V.ord F φ s r)
    {e x y} (hx : U.Row (F.obj X) s p e x y) :
    V.Row X r (φ p) (φ e) (Square.map (h.mapping X).stillMap x)
      (Trop.map (h.mapping X).merMap.hom y) := by
  exact hx.map _ _ (U.transport_toMer V h a _) (fun _ => a.trace)

lemma packet {s r} (a : U.ord.Transports V.ord F φ s r)
    {x y} (hx : U.Packet (F.obj X) s p x y) :
    V.Packet X r (φ p) (fun i => Square.map (h.mapping X).stillMap (x i))
      ((h.mapping X).dSeq y) where
  fit := a.fit hx.fit
  ok := hx.ok.map _
  rows := by
    obtain ⟨e,he,he',ε,hε,hε',hh⟩ := hx.rows
    exact ⟨φ e, (map_zero φ) ▸ h.ord.mono he, a.fit he', ε, hε, hε', fun i => by
      rw [← map_smul]; exact h.row a (hh i)⟩

variable [HaveOmega k]

lemma gen {x y} (hx : U.Gen (F.obj X) x p y) :
    V.Gen X (h.t.app X x) (φ p) (h.d.app X y) := by
  obtain ⟨s,x,y,hx,rfl,rfl⟩ := hx
  obtain ⟨r,a⟩ := h.ord.transports s
  exact ⟨_,_,_, h.packet a hx, (U.map_tensor V _ x).symm,
    ((h.mapping X).dmap_dsym hx.ok).symm⟩

lemma presented {x y} (hx : U.ext.Presented x p y) :
    V.ext.Presented (h.t.app X x) (φ p) (h.d.app X y) := by
  refine presented_induction hx ?_ ?_ ?_ ?_
  · exact fun _ _ _ _ hu => (h.gen ⟨_,_,_,hu,rfl,rfl⟩).presented
  · rw [map_zero,map_zero,map_zero]; exact .zero ..
  · intros; rw [map_add,map_add,map_add]; exact .add ‹_› ‹_›
  · intros; rw [map_smul,map_smul,map_smul]; exact .smul _ ‹_›

variable [IsSite D] [IsSite D']

/-- Comparison of lift extensions along the setup comparison. -/
def cmp : U.ext.Comparison V.ext F :=
  U.ext.makeComparison V.ext h.t h.d φ fun _ _ _ _ => h.presented

@[simp] lemma cmp_t : h.cmp.t = h.t := rfl
@[simp] lemma cmp_d : h.cmp.d = h.d := rfl
@[simp] lemma cmp_p : h.cmp.p = φ := rfl

lemma cmp_id (h : U.Compare U (.id D) .id) :
    h.cmp = Extension.Comparison.id U.ext :=
  Extension.Comparison.ext (decMor_id ..) (decMor_id ..) rfl

lemma cmp_along {F' : DisplayMap D' D} (h' : U.Compare V F' φ)
    (e : F.functor ⟶ F'.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    h.cmp.along e = h'.cmp :=
  Extension.Comparison.ext (decMor_along _ _ _ e he) (decMor_along _ _ _ e he) rfl

variable [IsSite D''] [W.Good]
  {G : DisplayMap D'' D'} {ψ : P' →ₗ[ℝ] P''}
  (h' : V.Compare W G ψ)

lemma cmp_comp (h'' : U.Compare W (G.comp F) (ψ.comp φ)) :
    h.cmp.comp h'.cmp = h''.cmp :=
  Extension.Comparison.ext (decMor_comp ..) (decMor_comp ..) rfl

lemma cmp_coherent {H : DisplayMap D'' D} (h'' : U.Compare W H (ψ.comp φ))
    (e : (G.comp F).functor ⟶ H.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    (h.cmp.comp h'.cmp).along e = h''.cmp :=
  Extension.Comparison.ext (decMor_coherent _ _ _ _ e he)
    (decMor_coherent _ _ _ _ e he) rfl

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Compare
