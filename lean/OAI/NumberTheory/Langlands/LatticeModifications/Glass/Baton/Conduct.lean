module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Baton
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Fireline

/-!
# Conducting plain tickets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Baton

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

variable (g : Baton b h D) {A : Badges} {x : r.Valid U A}

section

variable (yoke : Yoke (plain x) Z)
    (left : Spoken D (c.restrict yoke.lmem) (g.restrict yoke.lmem).score ((g.restrict yoke.lmem).tag yoke.c.left.valid))
    (right : Spoken D (c.restrict yoke.rmem) (g.restrict yoke.rmem).score ((g.restrict yoke.rmem).tag yoke.c.right.valid))
include left right

omit [∀ i, Subsingleton (Eval (C i))] in
lemma tied (nl : yoke.L.Nonempty) (nr : yoke.R.Nonempty) :
    yoke.Tied D ((g.restrict yoke.lmem).tag yoke.c.left.valid) ((g.restrict yoke.rmem).tag yoke.c.right.valid) (g.tag x) := by
  have l : yoke.c.left.A.Nonempty := left.dress.live nl
  have m : yoke.c.right.A.Nonempty := right.dress.live nr

  filter_upwards [v.wide D.H, left.fire.vote, right.fire.vote] with i wide a b' s t u
  let ol := (h.restrict yoke.lmem).openSeat i (h.localize yoke.lmem i s)
  let orr := (h.restrict yoke.rmem).openSeat i (h.localize yoke.rmem i s)
  have both : h.openSeat i s ↔ ol ∧ orr := by
    refine ⟨fun op => ⟨fun k => op (liftSlot yoke.lmem k), fun k => op (liftSlot yoke.rmem k)⟩,
      fun ⟨L, R⟩ k => ?_⟩
    rcases Finset.mem_union.mp (yoke.eq.ge k.2) with hk|hk
    · exact L ⟨k, hk⟩
    · exact R ⟨k, hk⟩
  by_cases op : h.openSeat i s
  · erw [tag, tag, tag, ite_eq_left op, ite_eq_left (both.mp op).1, ite_eq_left (both.mp op).2]
    refine (b.strike_split r D.Hpos.le wide _ yoke.c l m).trans ?_
    apply congrArg₂ (yoke.c.chime b D.H)
    · exact b.strike_local r _ _ fun _ ha => gather_restrict _ _ yoke.lmem
        (yoke.west.le (Finset.mem_image_of_mem _ ha))
    · exact b.strike_local r _ _ fun _ ha => gather_restrict _ _ yoke.rmem
        (yoke.east.le (Finset.mem_image_of_mem _ ha))

  · erw [tag, ite_eq_right op]
    rw [both, not_and_or] at op
    symm
    rcases op with op|op
    · erw [tag, ite_eq_right op]
      exact enamel_bot_left _ (v.W_pos i).le ((b' _).killed ..)
    · rw [show (g.restrict yoke.rmem).tag yoke.c.right.valid i (h.localize yoke.rmem i s) t u = ⊥ from ite_eq_right op]
      exact enamel_bot_right _ (v.W_pos i).le ((a _).killed ..)

lemma duet [U.CI] (fc : Forecast r b)
    (nl : yoke.L.Nonempty) (nr : yoke.R.Nonempty)
    (ord : ∀ i ∈ yoke.L, ∀ k ∈ yoke.R, i < k)
    (inside : h.In (plain x)) (d : (plain x).Dress N c) :
    Spoken D c g.score (g.tag x) where
  dress := d
  inside := inside
  compact k := by
    rcases Finset.mem_union.mp (yoke.eq.ge k.2) with hk|hk
    · exact left.compact ⟨k, hk⟩
    · exact right.compact ⟨k, hk⟩
  fire := by
    refine yoke.fire nl ord d.toStall (fc.mint d.toStall)
      (g.tied yoke left right nl nr) ?_ ?_ left.fire right.fire
    · intro i s a ha
      symm
      exact gather_restrict _ _ yoke.lmem (yoke.west.le (Finset.mem_image_of_mem _ ha))
    · intro i s a ha
      symm
      exact gather_restrict _ _ yoke.rmem (yoke.east.le (Finset.mem_image_of_mem _ ha))

end

lemma spoken [U.CI] (pier : Pier.{u} f l) (fc : Forecast r b) (nz : Z.Nonempty)
    (run : h.Running f) (x : r.Valid U A)
    (inside : h.In (plain x)) (d : (plain x).Dress N c) :
    Spoken D c g.score (g.tag x) := by
  induction Z using Finset.strongInductionOn generalizing A with
  | _ Z ih =>
    let k := Z.min' nz
    have hk : k ∈ Z := Finset.min'_mem _ _
    rcases (Z.erase k).eq_empty_or_nonempty with e|ne
    · have f : ∃ j, Z = {j} := ⟨k, by rw [← Finset.insert_erase hk, e];rfl⟩
      obtain ⟨j, rfl⟩ := f
      exact g.single pier fc run x inside d
    let yoke := (plain x).start d.slots k hk (fun s => (s rfl).elim)
    have left := (g.restrict yoke.lmem).single pier fc (run.restrict yoke.lmem) yoke.c.left.valid
      (inside.restrict yoke.c.cat.left yoke.lmem) (d.left yoke)
    have right := ih yoke.R (Finset.erase_ssubset hk)
      (g.restrict yoke.rmem) ne (run.restrict yoke.rmem) yoke.c.right.valid
      (inside.restrict yoke.c.cat.right yoke.rmem) (d.right yoke)
    refine g.duet yoke left right fc (Finset.singleton_nonempty k) ne ?_ inside d
    intro i hi j hj
    obtain rfl : i = k := Finset.mem_singleton.mp hi
    exact lt_of_le_of_ne (Z.min'_le j (yoke.rmem hj)) (Finset.mem_erase.mp hj).1.symm


set_option backward.isDefEq.respectTransparency.types false in
omit [∀ i, Subsingleton (Eval (C i))] in
/-- Bank split: at the same seat of this theater, across two whole words. -/
lemma split {A B G} (x : r.Valid U A) (y : r.Valid U B) (z : r.Valid U G)
    (cat : CatWords A B G) (nl : A.Nonempty) (nr : B.Nonempty) :
    ∀ᶠ i in U.f, ∀ s t u, g.tag z i s t u =
      enamel (r.bundleMerge (b.q i) P cat i) (v.width i * D.H)
        (g.tag x i s t u) (g.tag y i s t u) := by
  filter_upwards [v.wide D.H] with i wide s t u
  unfold tag
  split
  · exact b.strike_cat r D.Hpos.le wide _ nl nr cat
  · exact (enamel_bot_left _ (v.W_pos i).le (killed_cut_iff.mpr bot_le)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Baton
