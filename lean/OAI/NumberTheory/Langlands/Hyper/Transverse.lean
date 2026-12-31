module

public import OAI.NumberTheory.Langlands.Hyper.Entry

/-!
# Transverse labels give independent classes

Given any graded evaluation out of the base killing kernel differentials, it extends
out of hypercohomology by `Family.extend_eval`. On a transverse family of slot labels,
the marks may furthermore be assigned arbitrary values (`Family.Slot.assign`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [hk : CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family k Q F L}
  {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {a : Signed k A} {b : Signed k B}
  (r : Attach a.dga P.gr) {W : Submodule k L}

def Signed.Hom.asD {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {a : Signed k A} {b : Signed k B} (f : a.Hom b) : a.dga.Hom b.dga where
  toHom := f
  commute' _ := (map_zero f).symm

namespace Family

/-- Base classes vanish on kernel differentials. -/
lemma base_d (s : T.Solve W) (J : GrothendieckTopology C)
    (q) (hq : q ∈ P.ker W) :
    (P.ext T r).base.cls J (r.d q) = 0 := by
  change (P.ext T r).base.cls J (r.d ((⟨q,hq⟩ : P.ker W).val)) = 0
  generalize (⟨q,hq⟩ : P.ker W) = x
  induction x using (P.kerGr W).induction with
  | homog i x hx =>
    have h : P.gr.Homog i x := fun _ => congrArg Subtype.val (hx _)
    refine ((P.ext T r).base.rep J (r.degree.homog h)).eq_zero
      (fun X => Free.gen _ _ (P.solve s X x)) ?_ ?_ ?_
    · intro X Y u
      rw [(P.ext T r).tower.res_gen, P.solve_natural]
    · intro X
      rw [add_sub_cancel_right]
      exact (Free.degree_gen _ _).pres ((P.solve_degree s X).pres hx)
    · intro X
      rw [((P.ext T r).tower.rel X).d_gen]; rfl
  | add _ _ hx hy => rw [Submodule.coe_add,map_add,map_add,hx,hy,add_zero]

/-- Conversely the column splitting allows arbitrary evaluation killing those differentials. -/
lemma extend_eval [SplitResult] (h : T.Detected J W) (hA : a.From 0) (hQ : P.gr.From 1)
    (f : a.Hom b) (hf : ∀ q ∈ P.ker W, f (r.d q) = 0) :
    ∃ g : (RingH.signed J (P.ext T r).V).Hom b,
      ∀ x, g ((P.ext T r).base.cls J x) = f x := by
  obtain ⟨s⟩ := P.splitting r h hA hQ
  let d := (P.kernel T r W).rel
  have hx : ∀ q, b.dga.d ((0 : P.ker W →ₗ[k] B) q) = f.asD (d.d q) :=
    fun q => (hf q q.prop).symm
  let p := d.lift f.asD 0 Grade.degree_zero hx
  let g := d.dga.lift (p.toHom.comp d.dga.incl) (fun x => (p.commute x).symm)
  refine ⟨g.comp s.p, fun x => ?_⟩
  induction x using a.induction with
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | homog i x h =>
    let c : a.dga.closed := ⟨x,rfl⟩
    rw [((P.ext T r).base.rep J h).eq
        ((P.ext T r).base.rep_q J (x := c) h) (fun _ => rfl),
      Signed.Hom.comp_apply,s.base,DGA.Hom.onCoh_q]
    change p (Free.base a (P.kerGr W) x) = _
    exact d.lift_base f.asD _ _ hx x

namespace Slot

variable {U : Type} [AddCommGroup U] [Module k U]
  (s : P.Slot 1) (l : U →ₗ[k] L)

omit [CharZero k] in
/-- No nonzero parameter gives slot probe labels congruent to those of a label. -/
def Transverse (W : Submodule k L) : Prop :=
  ∀ q u, (∀ φ, P.b q φ + s.t φ • l u ∈ W) → u = 0

abbrev plus : Family k (Q × U) F L where
  gr := P.gr.prod (.pure k U 1)
  args := P.args
  b := P.b.coprod ((LinearMap.lsmul k L).flip.compl₂ s.t |>.comp l)
  balance t q φ := by
    change P.b (P.gr.scale t q.1) φ + s.t φ • l ((t:k) ^ (1:ℤ) • q.2) = P.b q.1 (P.args.scale t φ) + s.t (P.args.scale t φ) • l q.2
    rw [s.single,smul_eq_mul,mul_smul,map_smul,smul_comm,← P.balance]

lemma plus_from (hQ : P.gr.From 1) : (s.plus l).gr.From 1 := by
  intro i hi x hx
  obtain ⟨hx,hy⟩ := Grade.homog_prod _ _ |>.mp hx
  exact Prod.ext (hQ hi hx) (hy.zero_of_ne Grade.homog_pure hi.ne)

abbrev larger : (s.plus l).Slot 1 := ⟨s.t,s.single⟩

variable (f : a.Hom b) (y : U →ₗ[k] B) (hy : ∀ u, b.Homog 2 (y u))

include hy in
abbrev enlarge : Attach b.dga (s.plus l).gr where
  d := (f.toLinearMap.comp r.d).coprod (-y)
  degree := by
    clear hk
    intro t x
    change b.scale _ (f (r.d _) + - y _) = _ • (_ + - y ((t:k) ^ (1:ℤ) • _))
    rw [map_add,f.scale,r.degree,map_smul,map_neg,hy,show (2:ℤ) = 1+1 from rfl,
      zpow_add₀ t.ne_zero,mul_smul,smul_add,smul_neg,map_smul]; rfl
  closed _ := rfl

local notation "r'" => s.enlarge r l f y hy
local notation "P'" => s.plus l
local notation "E" => P.ext T r
local notation "G" => Family.ext P' T r'

omit [CharZero k] in
lemma enlarge_d (q u) : (r').d (q,u) = f (r.d q) + - y u := rfl

lemma larger_mark (t : T.Good J) (u) :
    (s.larger l).mark r' t (l u) = (G).base.cls J (y u) := by
  have h : ∀ φ, (P').b (0,u) φ = (s.larger l).t φ • l u := by
    intro φ
    change P.b 0 φ + _ = _
    rw [map_zero,LinearMap.zero_apply,zero_add]; rfl
  rw [(s.larger l).mark_eq r' t h
    ((Grade.homog_prod _ _).mpr ⟨P.gr.homog_zero _,Grade.homog_pure⟩),
    enlarge_d,map_zero,map_zero,zero_add,map_neg,neg_neg]

omit [CharZero k] in
lemma plus_b (q φ) : (P').b (q,0) φ = P.b q φ := by
  change _ + s.t φ • l 0 = _
  rw [map_zero,smul_zero,add_zero]; rfl

def includePackets (X) : P.packets T X →ₗ[k] (P').packets T X :=
  (P').build T (X := X) (V := P.packets T X) (σ := RingHom.id k)
     ((P.label T).prod 0) (P.valF T)
    (P.limited_valF T) (by
      intro x φ
      change _ = (P').b (P.label T x,0) φ
      rw [plus_b,P.lift])

lemma include_degree (X) :
    (P.packetGr T X).Degree ((P').packetGr T X) 0 (s.includePackets l X) :=
  Grade.degree_zero_iff.mpr fun t _ => (P').packets_ext T
    (Prod.ext rfl (map_zero ((Grade.pure k U 1).scale t))) fun _ => rfl

lemma include_d (X x) :
    ((G).tower.rel X).d (s.includePackets l X x) =
      f.asD (((E).tower.rel X).d x) := by
  change (r').d (P.label T x,0) = _
  rw [enlarge_d,map_zero,neg_zero,add_zero]
  rfl

def inclusion : (E).V.Hom (G).V where
  app X := ((E).tower.rel X).map _ f.asD _ (s.include_degree l X)
    (s.include_d r l f y hy X)
  natural {X Y} u x := by
    induction x using Free.induction a (P.packetGr T Y) with
    | base => rw [Attach.map_base,(E).tower.res_base,(G).tower.res_base,Attach.map_base]; rfl
    | gen => rw [Attach.map_gen,(E).tower.res_gen,(G).tower.res_gen,Attach.map_gen]; rfl
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

local notation "p" => s.inclusion r l f y hy

lemma inclusion_base (x) :
    RingH.post p ((E).base.cls J x) = (G).base.cls J (f x) := by
  induction x using a.induction with
  | homog i x hx =>
    refine (((E).base.rep J hx).post p).eq ((G).base.rep J (f.homog hx)) fun X => ?_
    exact ((E).tower.rel X).map_base _ _ _ (s.include_degree l X)
      (s.include_d r l f y hy X) _
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma inclusion_mark (t : T.Good J) (u) :
    RingH.post p (s.mark r t (l u)) = (G).base.cls J (y u) := by
  rw [← s.larger_mark r l f y hy t,mark_apply,mark_apply,RingH.post_ofH,H.post_post]
  apply congrArg RingH.ofH
  refine LinearMap.congr_fun (H.post_congr (zero_add _) ?_) _
  intro X x
  rw [Cycle.comp_app,LinearMap.comp_apply,entry_app,entry_app]
  exact ((E).tower.rel X).map_gen _ _ _ (s.include_degree l X)
    (s.include_d r l f y hy X) (s.part T X x)

include hy in
theorem assign [SplitResult] (t : T.Good J) (h : T.Detected J W)
    (hQ : P.gr.From 1) (hB : b.From 0)
    (hl : s.Transverse l W) (hf : ∀ q ∈ P.ker W, f (r.d q) = 0) :
    ∃ g : (RingH.signed J (E).V).Hom b,
      (∀ x, g ((E).base.cls J x) = f x) ∧ (∀ u, g (s.mark r t (l u)) = y u) := by
  have hz : ∀ x ∈ (P').ker W, (r').d x = 0 := by
    rintro ⟨q,u⟩ hq
    obtain rfl : u = 0 := hl q u hq
    rw [enlarge_d,map_zero,neg_zero,add_zero]
    exact hf q (fun φ => s.plus_b l q φ ▸ hq φ)
  obtain ⟨g,hg⟩ := extend_eval r' h hB (s.plus_from l hQ) (.id _) hz
  refine ⟨g.comp (RingH.post p), ?_, ?_⟩
  · intro x; rw [Signed.Hom.comp_apply,inclusion_base,hg]; rfl
  · intro u; rw [Signed.Hom.comp_apply,inclusion_mark,hg]; rfl

end Slot
end Family
end OAI.NumberTheory.Langlands.Hyper
