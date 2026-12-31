module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Descend
public import OAI.NumberTheory.Langlands.CohomTrio

/-!
# Divisor classes on the quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands


open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}

section
variable [G.DivPull]

variable (A) in
def stamp : A.Chord (fun P => fixed ℂ (A.D P).Test (Complexif (H.Labels G.Pt P))) where
  map i := ULift.moduleEquiv.symm.toLinearMap ∘ₗ renameC G H i.f ∘ₗ
    ULift.moduleEquiv.toLinearMap
  up _ _ := ULift.ext _ _ (Complexif.ext (relabel_id _) (relabel_id _))
  comp _ _ _ := ULift.ext _ _ (Complexif.ext (relabel_comp ..) (relabel_comp ..))

namespace Powers

variable (p : A.Powers d₀) [HaveOmega k]

/-- Reduced trial of lifts. -/
def trio : A.Trio where
  lo P := (A.trial P).complex.A
  mid P := (A.trial P).complex.M
  lab P := fixed _ _ (Complexif (H.Labels G.Pt P))
  l := A.lowC
  m := A.midC
  h := A.stamp
  e P := (Trial.Good.complex (T := A.trial P) (p.sound P).good).extn
  inj := midC_i
  π _ _ := rfl

def gradeTwo (N) : p.trio.Place (A.band N) where
  power P := (A.score N P).entry
  natural := act_entry N
  high P := (H.palette G.Pt P N).internal_entry (A.trial P).complex

end Powers

end

namespace Dance

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)


/-- Divisor tensors invariant under the group action. -/
abbrev Div : Submodule ℂ (TwistBy E (P.DvsC G.Pt)) :=
  E.fixed (fun g => Complexif.map (G.divPull (r.φ g)))

/-- Invariant label tensors. -/
abbrev Lab : Submodule ℂ (TwistBy E (Complexif (H.Labels G.Pt P))) :=
  E.fixed (fun g => renameC G H (r.φ g))

lemma div_fixed (x : r.Div E) (g l) :
    Complexif.map (G.divPull (r.φ g)) (x.val (l.comp (E.act g))) = x.val l :=
  (E.mem_fixed _ _).mp x.prop g l

lemma lab_fixed (x : r.Lab E) (g l) :
    renameC G H (r.φ g) (x.val (l.comp (E.act g))) = x.val l :=
  (E.mem_fixed _ _).mp x.prop g l

def ch : r.Div E →ₗ[ℂ] r.Lab E :=
  (TwistBy.post (H.chLabel G.Pt P)).restrict (by
    intro x hx
    refine (E.mem_fixed ..).mpr fun g l => ?_
    exact (rename_ch ..).trans (congrArg _ ((E.mem_fixed ..).mp hx g l)))

def sigma (x : r.Bg N E 2) : r.Lab E :=
  ⟨(H.palette G.Pt P N).σ ∘ₗ
    (TwistBy.twistEquiv E _ x.val).codRestrict _ ((r.base N).homog_slice E x),
   (E.mem_fixed ..).mpr (fun g l => by
     let t (k) : (H.B N P.n).gr.piece 2 := ⟨_,(r.base N).homog_slice E x k⟩
     change renameC G H _ ((H.palette G.Pt P N).σ (t _)) = _
     rw [← rename_sigma]
     exact congrArg _ (Subtype.ext ((r.base N).pull_slice E x g l)))⟩

variable [G.DivPull]

def send :
    r.Lab E →ₗ[ℂ] (scalars _ _).Hom (r.deck.tags.sys E (r.sys A.stamp)) where
  toFun x := .mk
    (fun _ => ULift.moduleEquiv.toLinearMap.smulRight
      (ULift.moduleEquiv.symm.toLinearMap.comp x.val))
    (fun v y => LinearMap.ext fun l => ULift.ext _ _ (by
      let g := r.deck.tag v
      change renameC G H (r.φ g) (y.down • x.val (l.comp (E.act g))) = y.down • x.val l
      rw [map_smul,r.lab_fixed]))
  map_add' x y := Cycle.ext fun _ t => LinearMap.ext fun l =>
    ULift.ext _ _ (smul_add t.down (x.val l) (y.val l))
  map_smul' c x := Cycle.ext fun _ t => LinearMap.ext fun l =>
    ULift.ext _ _ (smul_comm t.down c (x.val l))

lemma send_app (x X t l) :
    (r.send E x).app X t l = .up (t.down • x.val l) := rfl

namespace Step
variable {r s E} {F : Twist Δ} {b : r.Step s} {u : F →L[ℂ] E}

def div (h : b.Allow u) : s.Div F →ₗ[ℂ] r.Div E :=
  (TwistBy.map u (Complexif.map (G.divPull b.f))).restrict (by
    intro x hx
    refine (E.mem_fixed ..).mpr fun g l => ?_
    simp only [TwistBy.map_apply]
    have j : (l.comp (E.act g)).comp u = (l.comp u).comp (F.act (b.i g)) :=
      congrArg (fun v => l.comp v) (h g)
    have q : (G.divPull (r.φ g)).comp (G.divPull b.f) =
        (G.divPull b.f).comp (G.divPull (s.φ (b.i g))) := by
      erw [← G.divPull_comp,← G.divPull_comp,b.eqv]
    rw [j]
    refine Eq.trans ?_ (congrArg _ ((F.mem_fixed ..).mp hx (b.i g) (l.comp u)))
    exact Complexif.ext (DFunLike.congr_fun q _) (DFunLike.congr_fun q _))

lemma div_val (h : b.Allow u) (x) :
    (div h x).val = TwistBy.map u (Complexif.map (G.divPull b.f)) x.val := rfl

end Step

variable [HaveOmega k] (p : A.Powers d₀)

def mark : r.Lab E →ₗ[ℂ] r.Total N E :=
  ((p.gradeTwo N).mark r E).comp (r.send E)

/-- Cycle class of an invariant divisor tensor. -/
def c₁ : r.Div E →ₗ[ℂ] r.Total N E :=
  (r.mark N E p).comp (r.ch E)

lemma placed (x) : ((A.band N).internal r E).Diag (r.c₁ N E p x) ∧
    (Hyper.H.gr _ _ _).Homog 2 (r.c₁ N E p x) := by
  let v := (p.trio.downE r E).boundary (r.send E (r.ch E x))
  let c := p.gradeTwo N
  have h : (Hyper.H.gr _ _ _).Homog 2 (r.c₁ N E p x) :=
    (Hyper.H.degree_post (c.entryE r E)).homog v.prop
  refine ⟨(Internal.diag_iff _ h).mpr ?_,h⟩
  exact Internal.weight_of_post _ (c.entryE r E) (c.high_entryE r E) v.val

set_option backward.isDefEq.respectTransparency.types false in
lemma hear_c₁ (x l) :
    r.hear N E l (r.c₁ N E p x) =
      H.c₁ N (T := A.trial P) (p.sound P).good (x.val l) := by
  rw [Harmonic.c₁_apply]
  erw [Palette.mark_apply]
  let c := p.gradeTwo N
  exact congrArg RingH.ofH (c.slice_mark r E (r.send E (r.ch E x)) l
    (point (H.chLabel G.Pt P (x.val l))) (fun _ _ => rfl))

lemma transport_c₁ {F : Twist Δ} {b : r.Step s} {u : F →L[ℂ] E} (h : b.Allow u) (x) :
    (A.band N).transport h (s.c₁ N F p x) = r.c₁ N E p (Step.div h x) :=
  (p.gradeTwo N).transport_mark h (s.send F (s.ch F x))
    (r.send E (r.ch E (Step.div h x))) (fun _ t l => ULift.ext _ _ (by
      change renameC G H b.f (t.down • H.chLabel G.Pt Q (x.val (l.comp u))) = _
      rw [map_smul, rename_ch]
      rfl))

lemma boundary_zero (x : r.Lab E) (hx : ∀ l, x.val l ∈ A.cures P) :
    (p.trio.downE r E).boundary (r.send E x) = 0 := by
  let z := x.val.codRestrict _ hx
  let lift : (scalars _ _).Hom (r.deck.tags.sys E (r.sys A.midC)) :=
    .mk (fun X => ULift.moduleEquiv.toLinearMap.smulRight
        (((A.cure P).y (r.up X)).comp z)) (fun v y => by
      conv_lhs => rw [LinearMap.smulRight_apply,map_smul]
      refine congrArg (y.down • ·) (LinearMap.ext fun l => ?_)
      let g := r.deck.tag v
      exact (midC_cure (r.hop v) (z (l.comp (E.act g)))).trans
        (congrArg _ (Subtype.ext (r.lab_fixed E x g l))))
  exact (p.trio.downE r E).boundary_zero (r.send E x) lift (fun X y => by
    refine LinearMap.ext fun l => ULift.ext _ _ ?_
    change (A.trial P).complex.p (r.up X) (y.down • (A.cure P).y (r.up X) (z l)) = _
    rw [map_smul,(A.cure P).over]
    rfl)

lemma mark_zero (x : r.Lab E) (hx : ∀ l, x.val l ∈ A.cures P) :
    r.mark N E p x = 0 := by
  change Hyper.H.post _ ((p.trio.downE r E).boundary (r.send E x)).val = _
  rw [r.boundary_zero E p x hx]
  exact map_zero _

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
