module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Cup
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Tart
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Kitchen.Catering
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Carpus

/-!
# Paired pie service
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara

open Engine Rates Marks Pie Real
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape} {ι : Type} {T : Tiara a ι} {b : ℕ}
    {p : Nat.Primes} {l : S.Scope p}


open Garland

/- We launch a plain job per socket (`.inl`) plus two paired jobs per
buckle (`.inr`): inserting and pad-only. This job index is not
the scanner index (which would see left and right on the buckle). -/

variable (p)

private abbrev JobIx (T : Tiara a ι) := T.Socket ⊕ a.Buckle × Bool

private def hot (c : Code T.Finger b) (k : T.Socket) :=
  Cup.kit T.base p true k c.lever (c.gear (.inl k))

private def duo (c : Code T.Finger b) (j : a.Buckle) :=
  Tart.kit T p j c.lever (fun lane => c.gear (.inr (j,lane)))

private def stove (c : Code T.Finger b) : Kitchen T.base T.marks (JobIx T) b where
  tray
    | .inl k => T.base.cup p true k
    | .inr (j,_) => T.tart p j
  kit
    | .inl k => hot p c k
    | .inr (j,_) => duo p c j


variable (c : Code T.Finger b)

private abbrev plainSlice (o : T.Order b) (k : T.Socket) :=
  Cup.slice T.base p true k o.toCommand (T.plain o.y o.g k) 1

private def serve (D : ℕ) (o : T.Order b) : (stove p c).Order where
  dose := o.dose
  e
    | .inl k => plainSlice p o k
    | .inr (j,r) => Tart.slice T p j D o r

variable [Fintype ι]

set_option backward.isDefEq.respectTransparency.types false in
private def Scores (D : ℕ) (f : T.marks.Ranking b) :=
  ∀ s, f.score s =
    ∑ k, (hot p c k).score (zoom p D) s + ∑ j, (duo p c j).score (zoom p D) s

variable {p} {D : ℕ}
local notation "q" => zoom p D

set_option backward.isDefEq.respectTransparency.types false in
private lemma sum_jobs {V : Type} [AddCommMonoid V] (f : JobIx T → V) :
    ∑ x, f x = ∑ k, f (.inl k) + ∑ j, ∑ r, f (.inr (j,r)) := by
  rw [Fintype.sum_sum_type]
  exact congrArg _ (Fintype.sum_prod_type _)

omit [Fintype ι] in
private lemma scoreHot (s : T.marks.Song b) (k) :
    (hot p c k).score q s =
      (T.scan p (.inl k)).score s (c.gear (.inl k)) c.lever q := by
  rw [hot, Cup.score]
  rfl

omit [Fintype ι] in
private lemma scoreDuo (s : T.marks.Song b) (j) :
    (duo p c j).score q s =
      ∑ r, (T.scan p (.inr (j,r))).score s (c.gear (.inr (j,r))) c.lever q := by
  rw [duo, Tart.score]
  rfl
private lemma design (hg : T.Good p) (hq : Pie.Big b q) :
    ∃ (d : Code T.Finger b), ∃ f, Scores p d D f := by
  obtain ⟨d,h⟩ := Code.exists_good (T.scan p) hq hg.resolves
    (fun x => Fintype.card (S.Idx x.1))
  refine ⟨d, ⟨_, h.inj, h.mono.strictMono_of_injective h.inj⟩, fun s => ?_⟩
  change d.score (T.scan p) q s = _
  rw [Code.score, sum_jobs]
  symm
  simp_rw [scoreHot, scoreDuo]


set_option backward.isDefEq.respectTransparency.types false in
private lemma use (o : T.Order b) (hq : Pie.Big b q) :
    (serve p c D o).use q = o.use := by
  have single (k) : (plainSlice p o k).use q •
      (T.base.cup p true k).resources = T.plain o.y o.g k • point k := by
    rw [plainSlice, Cup.use hq, one_mul]
  have pair (j) : ∑ r, (Tart.slice T p j D o r).use q • (T.tart p j).resources =
      T.pair o.g j • ∑ lane, point (T.socket j lane) +
      T.pair o.h j • ∑ lane, point (T.socket j lane) := by
    rw [← Finset.sum_smul, Tart.use _ hq, Tart.resources, add_smul]
  rw [Kitchen.Order.use, sum_jobs]
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl (fun k _ => single k))
    (Finset.sum_congr rfl (fun j _ => pair j))) ?_
  rw [sum_point, Finset.sum_add_distrib]
  rw [← add_assoc]
  exact congrArg (· + T.spent o.h) (sub_add_cancel ..)


private def Loss (p : Nat.Primes) (c : Code T.Finger b)
    (x : a.Buckle → ℝ) : ∀ z, ((stove p c).tray z).pan.Cut → ℝ
  | .inl _ => 0
  | .inr (j,_) => Tart.losses T j (x j)

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype ι] in
private lemma plain_fare (o : T.Order b) (k i) :
    (plainSlice p o k).fare (hot p c k) q 1 i 0 =
      o.dose * (T.plain o.y o.g k * tally i.price (T.drift p k) +
        (1*o.tax) * ((hot p c k).score q o.aim - (hot p c k).score q i.song)) := by
  rw [plainSlice, Cup.fare, one_mul]
  simp only [drift, map_sum, map_smul, tally_point, smul_eq_mul]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma fare (hg : T.Good p) (hq : Pie.Big b q) {f} (hs : Scores p c D f)
    (o : T.Order b) (i x) :
    o.bill p f i x =
      ∑ z, ((serve p c D o).e z).fare ((stove p c).kit z) q 1 i (Loss p c x z) := by
  rw [sum_jobs]
  symm
  refine Eq.trans (congrArg₂ (· + ·)
      (Finset.sum_congr rfl (fun k _ => plain_fare c (D := D) o k i))
      (Finset.sum_congr rfl (fun j _ => Tart.fare j hg hq o (duo p c j) i (x j)))) ?_
  rw [Order.bill, Command.fare, hg.hope_eq, map_add, map_sum, map_sum, hs, hs]
  simp only [map_smul, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
             Finset.sum_sub_distrib]
  ring


set_option backward.isDefEq.respectTransparency.types false in
private lemma annual (hg : T.Good p) {f L K}
    (hs : Scores p c D f) (clean : (stove p c).Clean p D L K)
    {F₀ H} {v : PieSeason} {m} (op : (stove p c).Open l D L K F₀ H v m) :
    T.Issues l f D L K F₀ H v m := by
  intro w tag J _ o req
  let bake := fun j => serve p c D (o j)
  obtain ⟨r,cat⟩ := op.cater tag bake (C := Empty) Empty.elim 0 (by
    have bp := zero_le_one.trans op.one
    refine ⟨req.few, ?_, req.sum, ?_, by simpa, isEmptyElim, isEmptyElim⟩
    · intro j
      have h := req.regular j
      constructor
      · rintro (_|⟨_,_⟩) <;> rfl
      · rintro (k|⟨i,r⟩)
        · exact Cup.valid (zero_le_one.trans clean.one) bp h.toRegular
            (h.range.plain k) ⟨zero_le_one,le_rfl⟩
        · exact Tart.valid hg clean.one op.big h _
    · simp_rw [bake, use _ _ op.big]; exact req.capacity)
  refine ⟨r, cat.layout, ?_⟩
  intro u hu g mem
  obtain ⟨P,W,pw,plan⟩ := cat.plan u hu g mem
  refine ⟨P,W,pw, ?_⟩
  intro X hx ratio y lit
  refine (plan X hx ?_ y lit).1.mono ?_

  · rintro (_|⟨_,_⟩)
    · exact Cup.aligned
    · exact Tart.aligned ratio
  rintro exact _ ⟨i,cost,he,sees,rfl⟩
  refine ⟨1,⟨le_rfl,op.one⟩,fun _ => rfl,
    fun j => (o j).bill p f (i j) (cost j), ?_, rfl⟩
  intro j
  refine ⟨i j, Loss p c (cost j), ?_, ?_, fare c hg op.big hs _ _ _⟩
  · rintro h (_|⟨_,_⟩) <;> exact he h j
  · rintro (k|⟨a,r⟩)
    · refine Cup.bite (clean.good (.inl k)) ?_ ?_
      · rw [one_mul]; exact (sees j).small
      · rw [one_mul]; exact (sees j).usual
    · exact Tart.bite a hg hu.1 (sees j) r

public theorem transfer_of [HaveTrajectory] [HaveRep] [HaveBridge]
    (engine : Engine.API) : TransferAPI where
  yearly := by
    intro _ _ _ _ p l b D sz _ _ _ T hg
    obtain ⟨c,f,hs⟩ := design hg
      (Pie.Big.mk sz.large (by unfold zoom; positivity))
    refine ⟨f, ?_⟩
    intro L hL
    have good : ∀ z, ((stove p c).tray z).pan.Good p := by
      rintro (_|⟨_,_⟩)
      · exact Cup.good hg.toGood l.kinematics
      · exact Tart.good hg l.kinematics
    obtain ⟨K,hK,clean⟩ := ((Filter.eventually_ge_atTop 1).and
      ((stove p c).eventually_clean good D hL)).exists
    exact ⟨K,hK,fun F _ hH => (Kitchen.yearly_open engine l.kinematics l.heights sz hg.toGood
      clean hK F hH).mono (fun _ _ => annual c hg hs clean)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara
