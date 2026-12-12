module

public import OAI.NumberTheory.Transcendence.Geo.Affine.WLBoundary
public import OAI.NumberTheory.Transcendence.Geo.Betti.Purity
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.PD.PairPull
import OAI.NumberTheory.Transcendence.Geo.PD.SNC
import OAI.NumberTheory.Transcendence.Geo.PD.RelVanishing
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.PD.Equations

/-! # Weak Lefschetz with boundary via Thom deletion
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.WeakLefschetz

open Betti SFT Set Scheme.IdealSheafData

variable [Purity] [AnRegular] in

lemma delete {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [CommRing R]
    {n : ℤ} {X U : SFT S} {ι : Type} {D : ι → X.X.IdealSheafData}
    (h : X.π.SNC D) {i j : ι} (hne : j ≠ i)
    {u : U ⟶ X} (p : TruePair (X.closedImm (D j)) u)
    (hv : ZeroAt s R n X (D i))
    (hv' : ZeroAt s R (n-1) (X.closedSub (D j))
      ((D i).comap (X.closedImm (D j)).hom)) :
    ZeroAt s R n U ((D i).comap u.hom) := by
  have sq := (X.closedImm (D j)).isPullback_closedSub (D i)
  have tq := u.isPullback_closedSub (D i)
  have a := (p.of_pullback sq tq).thomPair_label (snc_closedSub h i) ⟨j,hne⟩ (by
    rw [ker_of_closed_pullback sq, ker_closedImm])
  have b := p.thomPair_label h j (X.ker_closedImm _)
  exact a.rel_zero_open b (isPullback_of_hom sq)
    (isPullback_of_hom tq).w hv (by
      rw [show n+1-2*(↑(1:ℕ):ℤ) = n-1 by omega]
      exact hv')

variable {K : Type} [Field K] {X U : SchFT K}

private lemma split (u : U ⟶ X) [IsOpenImmersion u.hom]
    {J : X.X.IdealSheafData} (V : X.X.Opens)
    (h : ∀ x, x ∈ range u.hom ↔ x ∈ V ∧ x ∉ J.support) :
    ∃ (Y : SchFT K) (a : Y ⟶ X) (b : U ⟶ Y), IsOpenImmersion a.hom ∧
      range a.hom = V ∧ TruePair (Y.closedImm (J.comap a.hom)) b ∧ b ≫ a = u := by
  let a := X.openImm V
  let b := u.openLift V (fun x _ => ((h _).mp ⟨x,rfl⟩).1)
  have e : b ≫ a = u := u.openLift_imm ..
  have e' : b.hom ≫ a.hom = u.hom := by rw [← comp_hom,e]
  have ha : range a.hom = V := V.range_ι
  refine ⟨_, a, b, inferInstance, ha, ⟨inferInstance, ?_, ?_⟩, e⟩
  · have : IsOpenImmersion (b.hom ≫ a.hom) := by rw [e']; infer_instance
    exact IsOpenImmersion.of_comp b.hom a.hom
  · rw [closedImm_hom, range_subschemeι, support_comap]
    ext y
    change y ∈ range b.hom ↔ a.hom y ∉ J.support
    have t : y ∈ range b.hom ↔ a.hom y ∈ range (b.hom ≫ a.hom) :=
      exists_congr (fun z => Subtype.val_injective.eq_iff.symm)
    rw [t, e', h]
    exact and_iff_right y.2

private lemma affine_comap (u : U ⟶ X) [IsAffineHom u.hom]
    {I : X.X.IdealSheafData} (ha : IsAffineOpen I.support.compl) :
    IsAffineOpen (I.comap u.hom).support.compl := by
  rw [support_comap]
  exact ha.preimage _

private lemma zero_compact (wl : Compact) (s : K →+* ℂ)
    [IsProper X.π] [Smooth X.π]
    {I : X.X.IdealSheafData} (ha : IsAffineOpen I.support.compl)
    (d : ℕ) (hd : ∀ x, X.π.rdim x = d)
    (n : ℤ) (hn : n < d) :
    ZeroAt (Sp.pt s) ℚ n X I := by
  let a := X.openImm I.support.compl
  have : IsAffine (X.openSub I.support.compl).X := ha
  exact wl s _ a d ⟨X.truePair_closedImm I, inferInstance, a.smooth_π,
    fun y => (a.rdim_π y).trans (hd _)⟩ n hn

theorem Boundary.assemblyStep : Purity → AnRegular → Compact → Boundary := by
  intro _ _ wl K _ s X U _ ι
  induction ι using (measure Nat.card).wf.induction generalizing X U with
  | _ ι ih =>
    intro D h i ha d hd u _ hu n hn
    have := h.smooth
    by_cases hex : ∃ j : ι, j ≠ i
    case neg =>
      have : IsIso u.hom :=
        (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,
          ⟨fun x => (hu x).mpr fun j hj => (hex ⟨j,hj⟩).elim⟩⟩
      have : IsProper U.π := by rw [← u.over]; infer_instance
      have := u.smooth_π
      exact zero_compact wl s (affine_comap u ha) d
        (fun x => (u.rdim_π x).trans (hd _)) n hn
    obtain ⟨j,hj⟩ := hex
    have := h.finite
    let κ := {k : ι // k ≠ j}
    let l : κ := ⟨i,hj.symm⟩
    have lt : Nat.card κ < Nat.card ι := by
      classical
      let := Fintype.ofFinite ι
      let := Fintype.ofFinite κ
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_lt_of_injective_of_notMem _ Subtype.val_injective
        (b := j) (fun ⟨k,hk⟩ => k.2 hk)
    -- Reinsert label j to factor U ↪ Y ↪ X.
    let V : X.X.Opens :=
      ⟨⋂ k : κ, ⋂ (_ : k ≠ l), ((D k.val).support : Set X.X)ᶜ,
        isOpen_iInter_of_finite (fun _ => isOpen_iInter_of_finite
          (fun _ => (D _).support.isClosed.isOpen_compl))⟩
    have hV (x) : x ∈ V ↔ ∀ k : κ, k ≠ l → x ∉ (D k.val).support :=
      mem_iInter₂
    have hu' (x) : x ∈ range u.hom ↔ x ∈ V ∧ x ∉ (D j).support := by
      rw [hu,hV]
      refine ⟨fun e => ⟨fun k hk => e k.val (fun t => hk (Subtype.ext t)), e j hj⟩,
        fun ⟨e,t⟩ k hk => ?_⟩
      by_cases hkj : k = j
      · subst k
        exact t
      · exact e ⟨k,hkj⟩ (fun h => hk (congrArg Subtype.val h))
    obtain ⟨Y,a,b,op,r,p,w⟩ := split u V hu'
    rw [← w, comp_hom, comap_comp]
    apply delete (a.snc_comap h) hj p
    · exact ih κ lt (h.restrict Subtype.val_injective) l ha d hd a
        (fun x => (Set.ext_iff.mp r x).trans (hV x)) n hn
    · -- Induction on the j-face
      let c := a.closedSub _ (D j) le_rfl
      have sq := a.isPullback_closedSub (D j)
      have : IsProper (X.closedSub (D j)).π := by rw [← (X.closedImm (D j)).over]; infer_instance
      have : IsOpenImmersion c.hom := MorphismProperty.of_isPullback sq.flip op
      rw [← comap_comp, ← sq.w, comap_comp]
      refine ih κ lt (snc_closedSub h j) l (affine_comap _ ha) (d-1)
        (pureDim_closedSub h j hd) c ?_ (n-1) (by omega)
      intro x
      rw [range_cart_sq sq, r]
      simp only [support_comap]
      exact hV _

end OAI.NumberTheory.Transcendence.WeakLefschetz
