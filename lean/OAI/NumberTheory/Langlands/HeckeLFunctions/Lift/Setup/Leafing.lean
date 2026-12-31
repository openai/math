module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Germs

/-!
# Maps of sequence rings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k]
  {D D' D'' : Display k} {P P' P'' : Type}
  [AddCommGroup P] [Module ℝ P] [Lattice P]
  [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  [AddCommGroup P''] [Module ℝ P''] [Lattice P'']
  {U : Setup D P} {V : Setup D' P'} {W : Setup D'' P''}
  {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'}
  [U.Good] [V.Good] [W.Good]


variable (V) {X : D.Test}

lemma reel_remap (Y : D'.Test)
    (f : X.base.unop ⟶ Y.base.unop)
    (h : ∀ s : U.ord.S, ∃ t, (V.ord.patch t).on Y ≤ preim f.hom.toRingHom ((U.ord.patch s).on X)) :
    ∃ φ : U.N X →+* V.N Y,
      ∀ s t (h : (V.ord.patch t).on Y ≤ preim f.hom.toRingHom ((U.ord.patch s).on X)) x,
        φ (U.reel X s x) = V.reel Y t (thread (Reg.pullO f h) x) := by
  choose t ht using h
  let g s := (V.reel Y (t s)).comp (thread (Reg.pullO f (ht s)))
  have e s t' (h' : (V.ord.patch t').on Y ≤ preim f.hom.toRingHom ((U.ord.patch s).on X)) x :
      g s x = V.reel Y t' (thread (Reg.pullO f h') x) := by
    dsimp [g]
    rw [← reel_res (le_sup_left (b := t')), ← reel_res (le_sup_right (a := t s) (b := t'))]
    unfold Orders.res
    rw [← thread_comp, ← thread_comp, Reg.pullO_resO, Reg.pullO_resO]

  obtain ⟨φ,hφ⟩ := draft_reel g
    (fun s _ _ h => reel_tail (h.mono fun _ h => congrArg (Reg.pullO f (ht s)) h))
    (by
      intro s s' le x
      refine Eq.trans ?_ (e s (t s') ((ht s').trans (preim_mono _ (U.ord.patch_anti le X))) x).symm
      dsimp [g]
      unfold Orders.res
      rw [← thread_comp, Reg.resO_pullO])
  exact ⟨φ, fun _ _ _ _ => (hφ ..).trans (e ..)⟩

variable {V}
namespace Compare
variable (a : U.Compare V F φ)

include a in
private lemma ncmp_exists (Y) :
    ∃ ψ : U.N (F.obj Y) →+* V.N Y,
      ∀ s t (h : (V.ord.patch t).on Y ≤ (U.ord.patch s).on (F.obj Y)) x,
        ψ (U.reel _ s x) = V.reel Y t (thread (Reg.resO h) x) := by
  obtain ⟨ψ,hψ⟩ := reel_remap (X := F.obj Y) (U := U) V Y (𝟙 _) (fun s =>
    let ⟨t,h⟩ := a.ord.transports s
    ⟨t,h.patch Y⟩)
  exact ⟨ψ, fun _ _ h x => (hψ _ _ h x).trans (by erw [Reg.pullO_id])⟩

/-- Comparison of sequences for a substitution. -/
@[no_expose] def ncmp (Y) := (a.ncmp_exists Y).choose

variable {Y : D'.Test}

lemma ncmp_reel {s t} (h : (V.ord.patch t).on Y ≤ (U.ord.patch s).on (F.obj Y)) (x) :
    a.ncmp Y (U.reel _ s x) = V.reel Y t (thread (Reg.resO h) x) :=
  (a.ncmp_exists Y).choose_spec s t h x

lemma ncmp_reel_map {s t} (h : U.ord.Transports V.ord F φ s t) (x) :
    a.ncmp Y (U.reel _ s x) = V.reel Y t (thread (h.map Y) x) :=
  a.ncmp_reel (h.patch Y) x


set_option backward.isDefEq.respectTransparency.types false in
lemma ncmp_natural {Y' : D'.Test} (f : Y' ⟶ Y) (x) :
    a.ncmp Y' (U.np (F.map f) x) = V.np f (a.ncmp Y x) := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  obtain ⟨t,h⟩ := a.ord.transports s
  rw [np_reel, a.ncmp_reel (h.patch Y'), a.ncmp_reel (h.patch Y), np_reel]
  unfold Orders.pull
  rw [← thread_comp, ← thread_comp, Reg.pullO_resO, Reg.resO_pullO]
  congr 3
  exact Reg.congr_pullO (by rw [F.base_map])

lemma ncmp_id (a : U.Compare U (.id D) .id) (X : D.Test) (x) :
    a.ncmp X x = x := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  rw [a.ncmp_reel (t := s) le_rfl]
  exact reel_res le_rfl x



omit [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good] in
private lemma vertical {E : Display k} (M H : DisplayMap E D)
    {Z : E.Test} (e : M.obj Z ⟶ H.obj Z) (he : baseMap e = 𝟙 _)
    (s : U.ord.S) :
    ∃ hx : (U.ord.patch s).on (M.obj Z) ≤ (U.ord.patch s).on (H.obj Z),
      U.ord.pull s e = Reg.resO hx := by
  unfold Orders.pull
  generalize_proofs h
  revert h
  rw [he, unop_id]
  exact fun h => ⟨h,Reg.pullO_id h⟩

lemma ncmp_vertical {H : DisplayMap D' D}
    (c : U.Compare V H φ) (e : F.obj Y ⟶ H.obj Y) (he : baseMap e = 𝟙 _) x :
    a.ncmp Y (U.np e x) = c.ncmp Y x := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  obtain ⟨hx,eq⟩ := vertical F H e he s
  obtain ⟨t,h⟩ := a.ord.transports s
  rw [np_reel, a.ncmp_reel (h.patch Y), eq, ← thread_comp]
  rw [Reg.resO_resO, c.ncmp_reel ((h.patch Y).trans hx)]

variable {G : DisplayMap D'' D'} {ψ : P' →ₗ[ℝ] P''}
  (b : V.Compare W G ψ)

lemma ncmp_coherent {H : DisplayMap D'' D}
    (c : U.Compare W H (ψ.comp φ)) (Z : D''.Test)
    (e : F.obj (G.obj Z) ⟶ H.obj Z) (he : baseMap e = 𝟙 _) x :
    b.ncmp Z (a.ncmp _ (U.np e x)) = c.ncmp Z x := by
  obtain ⟨s,x,rfl⟩ := via_reel x
  obtain ⟨hx,eq⟩ := vertical (Z := Z) (G.comp F) H e he s
  change (U.ord.patch s).on (F.obj (G.obj Z)) ≤ _ at hx
  change U.ord.pull s e = Reg.resO hx at eq
  obtain ⟨t,h⟩ := a.ord.transports s
  obtain ⟨u,i⟩ := b.ord.transports t
  rw [np_reel,a.ncmp_reel (h.patch _),b.ncmp_reel (i.patch Z),eq]
  rw [← thread_comp, Reg.resO_resO, ← thread_comp, Reg.resO_resO]
  rw [c.ncmp_reel ((i.patch Z).trans ((h.patch _).trans hx))]

end Compare
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
