module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.PointProof
public import OAI.NumberTheory.Transcendence.Eff.Polynomial

/-! # Effective regular functions

Most operations are immediate by symbolic evaluation. We enumerate
sections via maps, using a presented spectrum of a polynomial ring.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.RegProof

open AGFrame Symbolic

open Scheme.pt

/-! ## Raw operations -/

lemma rawConst : GoalOf @RegAPI.rawConst := by
  eff_intro' R X U
  eff_split <;> eff_aux eff_apply introReg
  · simp only [map_zero]; eff
  · simp only [map_one]; eff

@[local effect] lemma rawBin : GoalOf @RegAPI.rawBin := by
  eff_intro' R X U f g
  eff_split
  · eff_semi_via EveryPt X (fun _ _ _ x => x.support ∈ U → x.eval f = x.eval g)
    · eff
    · constructor
      · intro h x hx
        simpa only [eval_ptOs] using h (X.X.ptOs x) (by rwa [support_ptOs])
      · exact fun h _ _ _ x hx => x.eval_congr (h _ hx)
  eff_split
  · eff_aux eff_apply introReg
    simp only [map_add]; eff
  eff_split
  · eff_aux eff_apply introReg
    simp only [map_sub]; eff
  · eff_aux eff_apply introReg
    simp only [map_mul]; eff

lemma rawNeg : GoalOf @RegAPI.rawNeg := by
  eff_intro' R X U f
  eff_aux eff_apply introReg
  simp only [map_neg]; eff

lemma rawPow : GoalOf @RegAPI.rawPow := by
  eff_intro' R X U f n
  eff_aux eff_apply introReg
  simp only [map_pow]; eff


lemma rawMap [SubAPI] : GoalOf @RegAPI.rawMap := by
  eff_intro' R S X Y f V g
  eff_aux eff_apply introReg
  eff_intro' A ρ G x _ hx
  have : (f.pt x).support ∈ V := hx
  rw [← eval_pt]; eff

lemma rawMapTop : GoalOf @RegAPI.rawMapTop := by
  eff_intro' R S X Y f g
  eff_aux eff_apply introReg
  simp only [← eval_pt]; eff

lemma rawRes : GoalOf @RegAPI.rawRes := by
  eff_intro' R X U V h f
  eff_aux eff_apply introReg
  eff_intro' A ρ G x _ hx
  eff_apply evalT R A ρ G R X V f x (h hx) <;> eff

lemma spRaw : GoalOf @RegAPI.spRaw := by
  eff_intro' R r
  eff_aux eff_apply introReg
  eff_intro' A ρ G x h _
  rw [Sp.eval_raw, ← pt_id x, h, Sp.toRingHom_pt]
  eff

lemma spCoord : GoalOf @RegAPI.spCoord := by
  eff_intro' R S X f U s
  eff_aux eff_apply introReg
  simp only [Scheme.Hom.eval_spCoord]; eff [ofPtBase]


/-! ## Sections -/

section
variable {A : Type} [CommRing A] [IsLocalRing A]
variable {X Y : Scheme.{0}}

/-- Local evaluation on sections. -/
def readAt (x : X.pt A) (U : X.Opens) (h : x.support ∈ U) : Γ(X,U) →+* A :=
  x.evalOs.comp (X.germOs U _ h)

lemma read_eq (x : X.pt A) (U : X.Opens) (h) (s) :
    readAt x U h s = x.eval (X.rawOf U s) := by
  rw [eval_def, X.rawOf_apply _ h]; rfl

lemma read_top (x : X.pt A) (s) :
    readAt x ⊤ (Set.mem_univ x.support) s = x.evalΓ s := by
  rw [read_eq,eval_rawOf_top]

lemma read_basic (x : X.pt A) (U : X.Opens) (s : Γ(X,U)) :
    x.support ∈ X.basicOpen s ↔ ∃ h, IsUnit (readAt x U h s) := by
  simp only [readAt,RingHom.comp_apply,isUnit_map_iff]
  exact ⟨fun hx => ⟨X.basicOpen_le s hx,(X.mem_basicOpen s _ _).mp hx⟩,
    fun ⟨h,he⟩ => (X.mem_basicOpen s _ h).mpr he⟩

lemma read_res (x : X.pt A) {U V : X.Opens} (i : Opposite.op U ⟶ Opposite.op V)
    (h) (s) :
    readAt x V h (X.presheaf.map i s) = readAt x U (leOfHom i.unop h) s :=
  congrArg x.evalOs (X.germOs_res i.unop _ h s)


lemma read_app (f : X ⟶ Y) (x : X.pt A) (U : Y.Opens) (h) (s) :
    readAt x _ h (f.app U s) = readAt (f.pt x) U h s := by
  exact (congrArg x.evalOs (f.mapOs_germOs U x.support h s)).symm.trans
    (DFunLike.congr_fun (evalOs_pt f x).symm (Y.germOs U _ h s))

lemma read_appLE (f : X ⟶ Y) (x : X.pt A) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (hx) (s) :
    readAt x _ hx (f.appLE U V h s) = readAt (f.pt x) U (h hx) s := by
  rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply, read_res, read_app]

lemma top_inv (U : X.Opens) :
    U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := by
  rw [U.ι_appLE, U.topIso_inv]
  rfl

lemma read_topIso (x : X.pt A) (U : X.Opens) (h) (s) :
    readAt x U h (U.topIso.hom s) = (x.restrict U h).evalΓ s := by
  have (t : Γ(X,U)) :
      readAt x U h t = (x.restrict U h).evalΓ (U.topIso.inv t) := by
    let xr := x.restrict U h
    have ht := read_appLE U.ι xr U ⊤ U.ι_preimage_self.ge
      (Set.mem_univ xr.support) t
    rw [top_inv]
    calc
      readAt x U h t = x.eval (X.rawOf U t) := read_eq x U h t
      _ = (U.ι.pt xr).eval (X.rawOf U t) :=
        congrArg (fun v => v.eval (X.rawOf U t)) (x.pt_restrict U h).symm
      _ = readAt (U.ι.pt xr) U _ t := (read_eq ..).symm
      _ = readAt xr ⊤ (Set.mem_univ xr.support) (U.ι.appLE U ⊤ U.ι_preimage_self.ge t) := ht.symm
      _ = xr.evalΓ _ := read_top ..
  rw [this, Iso.hom_inv_id_apply]

end


@[local effect] lemma readT :
    Can (SL D A δ G, RR R, ESCH R X, ALL x, kPt G X x ⟶ₑ
      ALL (U : X.X.Opens) (h : x.support ∈ U), INPUT s, kT G (readAt x U h s)) := by
  simp only [read_eq]; eff

lemma introRead :
    Can (ER R, ESCH R X, INPUT U : X.X.Opens, ALL s : Γ(X.X,U),
      (SYMBOLICPT R X A ρ G x _h, ALL hx, kT G (readAt x U hx s)) ⟶ₑ getE s) := by
  simp only [read_eq]
  exact introSection

lemma basicOpen : GoalOf @RegAPI.basicOpen := by
  eff_intro' R X U s
  eff_aux eff_apply introOpen
  simp only [read_basic]; eff

lemma res : GoalOf @RegAPI.res := by
  eff_intro' R X U V i s
  eff_aux eff_apply introRead
  simp only [read_res]; eff

@[local effect] lemma app [SubAPI] : GoalOf @RegAPI.app := by
  eff_intro' R S X Y f
  eff_split
  · eff_intro s
    eff_aux eff_apply introGlobal
    simp only [← evalΓ_pt]; eff
  eff_split
  · eff_intro U s
    eff_aux eff_apply introRead
    eff_intro' A ρ G x _ hx
    have hm : (f.pt x).support ∈ U := hx
    have he : readAt x _ hx (f.app U s) = readAt (f.pt x) U hm s :=
      read_app f x U hx s
    erw [he]
    eff_apply readT R A ρ G S Y (f.pt x) U hm s <;> eff
  · eff_intro U V h s
    eff_aux eff_apply introRead
    eff_intro' A ρ G x _ hx
    have hm : (f.pt x).support ∈ U := h hx
    have he : readAt x V hx (f.appLE U V h s) = readAt (f.pt x) U hm s :=
      read_appLE f x U V h hx s
    erw [he]
    eff_apply readT R A ρ G S Y (f.pt x) U hm s <;> eff

lemma appIso [SubAPI] [FullMapAPI] : GoalOf @RegAPI.appIso := by
  eff_intro' R X Y f U
  eff_rep
  rw [Scheme.Hom.appIso_hom']
  eff


lemma restrictPt :
    Can (SL D A δ G, ERING R, SCH R X,
      ALL x, kPt G X x ⟶ₑ ALL U h, kPt G (X.openSub U) (x.restrict U h)) := by
  eff_intro' D A δ G R X x U h
  eff_split
  · eff_change kNames G X (U.ι.pt (x.restrict U h))
    rw [pt_restrict]; eff
  · rw [← (X.openImm U).pt_over, show (X.openImm U).hom.pt (x.restrict U h) = x from
      x.pt_restrict U h]
    eff

@[local effect] lemma topIsoRule [SubAPI] : GoalOf @RegAPI.topIso := by
  eff_intro' R X U s
  eff_aux eff_apply introRead
  eff_intro' A ρ G x _ hx
  delta topIso
  erw [read_topIso]
  eff_apply globalT R A ρ G R (X.openSub U) s <;> eff [restrictPt]


/-! ## Section ring -/

lemma sectionsOps :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens, ringOps Γ(X.X,U)) := by
  eff_intro' R X U
  eff_split
  · eff_split
    · eff_split
      · eff_aux eff_apply introRead
        simp only [map_zero]; eff
      · eff_intro s t
        eff_aux eff_apply introRead
        simp only [map_add]; eff
    · eff_split
      · eff_aux eff_apply introRead
        simp only [map_one]; eff
      · eff_intro s t
        eff_aux eff_apply introRead
        simp only [map_mul]; eff
  · eff_intro s
    eff_aux eff_apply introRead
    simp only [map_neg]; eff

lemma sectionsEq :
    Can (ERING R, ESCH R X, INPUT U : X.X.Opens, semiEqE Γ(X.X,U)) := by
  eff_intro' R X U s t
  eff_semi_via rawAgree X U (X.X.rawOf U s) (X.X.rawOf U t)
  · eff
  · refine ⟨fun h => X.X.germOs_ext fun x hx => ?_,by rintro rfl; intro; simp⟩
    simp only [← X.X.rawOf_apply _ hx]
    exact h x hx

/-! ### Enumeration via maps to a polynomial spectrum -/

@[local effect] lemma poly : GoalOf @ViewAPI.poly := by
  eff_intro' R
  eff_rep
  eff_change getE (AP.mk 1 (⟨[]⟩ : Eqns R (Fin 1))) ∧ₑ
    getE (fun _ : Fin 1 => Polynomial.X (R := R))
  eff

open scoped Polynomial


@[local effect] lemma globals [SchAPI] :
    Can (ERING R, ESCH R X, enumerate Γ(X.X,⊤)) := by
  eff_intro' R X
  let v := RingView.poly R
  eff_enum fun f : X ⟶ v.spec => Sp.adj (R := R[X]) f.hom Polynomial.X
  · intro s
    let p := Polynomial.eval₂RingHom (Sp.adj X.π) s
    have h : Sp.adj.symm p ≫ Sp.map Polynomial.C = X.π := by
      apply Sp.adj.injective
      ext
      rw [Sp.adj_comp_map, Equiv.apply_symm_apply]
      simp [p]
    refine ⟨⟨_,h⟩,?_⟩
    change Sp.adj (Sp.adj.symm p) _ = _
    rw [Equiv.apply_symm_apply]
    simp [p]
  · eff
  · eff_intro f
    eff_aux eff_apply introGlobal
    eff_intro' A ρ G x _
    rw [evalΓ_adj]
    eff_change kT G (v.atPoint (f.hom.pt x) Polynomial.X)
    eff

@[local effect] lemma sections [SchAPI] [SubAPI] : GoalOf @RegAPI.sections := by
  eff_intro' R X U
  eff_split
  · eff_apply sectionsOps <;> eff
  eff_split
  · eff_apply sectionsEq <;> eff
  eff_enum ⇑(topIso X U).hom
  · exact fun s => ⟨_, (topIso X U).inv_hom_id_apply s⟩
  · eff
  · eff


@[local effect] lemma invRule : GoalOf @RegAPI.inv := by
  eff_intro' R S f s
  eff_search_eq fun x => f x = s
  · intro x
    exact ⟨fun h => by rw [← h, IsIso.hom_inv_id_apply],
      by rintro rfl; exact IsIso.inv_hom_id_apply ..⟩
  · eff
  · eff

/-! ## Spectrum -/

lemma global : GoalOf @RegAPI.global := by
  eff_intro' R
  eff_have : getE (⇑(globalBase R))
  · eff_intro r
    eff_aux eff_apply introGlobal
    eff_intro' A ρ G x h
    erw [evalΓ_global, ← pt_id x, h, Sp.toRingHom_pt]
    eff
  eff_split
  · eff
  eff_intro s
  eff_search_eq fun r => globalBase R r = s
  · exact fun _ => (globalBase R).eq_symm_apply.symm
  · eff
  · eff [sectionsEq]

lemma adj : GoalOf @RegAPI.adj := by
  eff_intro' R S X f s
  eff_aux eff_apply introGlobal
  simp only [evalΓ_adj]; eff [ofPtBase]

lemma adjSymm : GoalOf @RegAPI.adjSymm := by
  eff_intro' R S X g
  eff_aux eff_apply introFull
  eff_intro' A ρ G x _
  eff_have : kSp G ((Sp.adj.symm g).pt x)
  · eff_intro s
    rw [← evalΓ_adj, Equiv.apply_symm_apply]
    eff
  eff

lemma sp : GoalOf @RegAPI.sp := by
  eff_intro' R S u
  eff_aux eff_apply introFull
  eff_intro' A ρ G x h
  erw [← pt_id x, h]
  eff


/-! ## Ideals -/

open Scheme.IdealSheafData

lemma eval_ofIdealTop {A : Type} [CommRing A] [IsLocalRing A] {X : Scheme.{0}}
    (I : Ideal Γ(X, ⊤)) (x : X.pt A) :
    (ofIdealTop I).eval x = I.map x.evalΓ := by
  obtain ⟨U,h⟩ := exists_mem_affine x.support
  rw [eval_eq, ← map_germOs_ideal _ U _ h, ofIdealTop_ideal,
    Ideal.map_map, Ideal.map_map]
  refine congrArg (fun f => I.map f) (RingHom.ext fun s => ?_)
  exact (read_res x (homOfLE le_top).op h s).trans (read_top x s)

@[local effect] lemma ofIdeal : GoalOf @RegAPI.ofIdeal := by
  eff_intro' R X (I,t)
  eff_obtain L h := t
  change Ideal.span {s | s ∈ L} = I at h
  eff_aux eff_apply introIdeal
  eff_intro' A ρ G x _
  rw [eval_ofIdealTop, ← h, Ideal.map_span, Ideal.span_eq_bot, Set.forall_mem_image]
  eff_change kP G (∀ s ∈ L, x.evalΓ s = 0)
  eff

variable [SchAPI] [SubAPI]

@[local effect] lemma idealAffine :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      INPUT I : X.X.IdealSheafData, getE (equivOfIsAffine I)) := by
  eff_intro' R X I
  eff_search_eq fun J => ofIdealTop J = I
  · exact fun _ => equivOfIsAffine.symm_apply_eq
  · eff
  · eff


lemma ideal [FullMapAPI] : GoalOf @RegAPI.ideal := by
  eff_intro' R X I U
  have : IsAffine (X.openSub U.1).X := U.2
  eff_via (equivOfIsAffine (I.comap (X.openImm U.1).hom)).map (topIso X U.1).hom.hom
  · eff
  · have e : equivOfIsAffine (I.comap (X.openImm U.1).hom) =
        (I.ideal U).map (topIso X U.1).inv.hom := by
      delta topIso
      rw [top_inv]
      exact ideal_comap I _ U ⟨_, isAffineOpen_top _⟩ _
    rw [e, Ideal.map_map]
    have c : (topIso X U.1).hom.hom.comp (topIso X U.1).inv.hom = RingHom.id _ :=
      RingHom.ext (fun _ => (topIso X U.1).inv_hom_id_apply _)
    rw [c,Ideal.map_id]


theorem assemblyStep [FullMapAPI] : RegAPI where
  inv := invRule
  sections := sections
  res := res
  app := app
  appIso := appIso
  basicOpen := basicOpen
  topIso := topIsoRule
  ofIdeal := ofIdeal
  ideal := ideal
  global := global
  adj := adj
  adjSymm := adjSymm
  sp := sp
  rawConst := rawConst
  rawBin := rawBin
  rawNeg := rawNeg
  rawPow := rawPow
  rawMap := rawMap
  rawMapTop := rawMapTop
  rawRes := rawRes
  spRaw := spRaw
  spCoord := spCoord

end OAI.NumberTheory.Transcendence.Effective.RegProof
