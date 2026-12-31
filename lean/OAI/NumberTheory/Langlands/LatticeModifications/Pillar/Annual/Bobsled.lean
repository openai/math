module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.SalaryGap
import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Signed slab test with height caps

Obtain raw KS gap conclusion on the capped plates. Include the first static
axis by the empty-word operation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Pond Fire Filter
open scoped Ac

variable {I σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M}
  {s : Station I} {O : Orchard σ} {q : Annual s p O H}
variable {m : I → Marker}

open Mirror Cube

variable {n : ℕ}

section
open RotorSet
variable {N : Ac.{0}} [Tensor N] {P : N}

def bare (u : Mor (tUnit N) P) (D : N) : Mor D (P ⊗ₒ D) :=
  (tLUnit D).inv ≫ₐ u ▷ₐ D

def bald (u : Mor (tUnit N) P) : Spigot P :=
  ⟨_,bare u (tUnit N)⟩

theorem bare_runs {Z : Fin (n+1) → N} {x : ∀ j, Spigot (Z j)} {r : Mixer Z}
    {rank : N → ℝ} (one : rank (tUnit N) = 1)
    (u : Mor (tUnit N) (Z 0)) (x0 : x 0 = bald u) (r0 : r.send 0 = bare u _)
    (tail : (Mixer.mk r.C (fun j : Fin n => r.send j.succ)).Runs rank (fun j => x j.succ)) :
    r.Runs rank x := by
  refine ⟨tail.one, Fin.cases (by rw [x0]; exact one) tail.single, Fin.cases ?_ ?_⟩
  · rw [x0]
    refine ⟨_,(tRUnit r.C).symm, ?_, fun i _ => ⟨r.send i, ?_⟩⟩
    · simp only [r0,Carries,Mixer.last,bald,bare,carry,pad]
      strings
    · unfold Carries pad; strings
  · intro j
    obtain ⟨B,e,h,k⟩ := tail.split j
    refine ⟨B,e,h, Fin.cases (fun _ => ⟨bare u B,?_⟩)
      (fun i ne => k i fun a => ne (congrArg _ a))⟩
    rw [r0]; unfold Carries bare pad; strings

theorem bald_plug (u : Mor (tUnit N) P) {X} {f : Mor (X ⊗ₒ P) X}
    (e : X ◁ₐ u ≫ₐ f = (tRUnit X).hom) :
    Palet.plug (bald u).val f = aid _ := by
  trans ((tRUnit X).inv ≫ₐ X ◁ₐ u ≫ₐ f) ▷ₐ _
  · simp only [Palet.plug,bald,bare]
    strings
  · rw [e]
    strings
end

section
variable {j : I} {A : Tokens}

set_option backward.isDefEq.respectTransparency.types false in
theorem bald_price (q : Annual s p O H) (U V : (p j).Cut (M.V j A)) :
    (q.G j).fee (bald (M.book j).unit) U ((M.book j).mul A ∅ A) V =
      @drop (q.shop j) _ U V := by
  have v : (M.book j).Valid A := valid_inventory ..
  rw [Palet.fee,bald_plug _ (v.runit le_rfl),Palet.cost,Palet.map,
    AF.map_aid,Mor.aid_push,← (q.G j).sup]
  simp only [Palet.size,bald,(q.G j).sz,(q.G j).unit_rank,mul_one]
  rfl
end

section
variable {Y : Fin n → I → Tokens} {E : Battery M}

def snowshoes (x : ∀ j, Button M (Y j)) : ∀ j, Button M (Band.gains Y j) :=
  Fin.cases (fun i => bald (M.book i).unit) x

def sled (f : ∀ j, StepOp (Y j) E) : ∀ j, StepOp (Band.gains Y j) E :=
  Fin.cases (fun i => bare (M.book i).unit _) f

theorem plays_sled {f : ∀ j, StepOp (Y j) E} {x : ∀ j, Button M (Y j)}
    (a : Plays s f x) : Plays s (sled f) (snowshoes x) :=
  a.mono fun i hi => bare_runs (M.bench i).rank_unit (M.book i).unit rfl rfl hi

end

variable {τ : Type} {P : Orchard τ} {R : P.Road O}
variable {Y : Fin n → I → Tokens}

section
variable (q) (T : Net R (n+1)) (h : Vtx (n+1) → H) (A : Vtx (n+1) → I → Tokens)
  (x : ∀ j, Button M (Y j))

def race : Session q.shop T where
  P j := q.wire (Band.gains Y j)
  X u := q.wire (A u)
  S u := q.polar (h u) (A u)
  x := snowshoes x
  f u v j _ i := (M.book i).mul (A u i) (Band.gains Y j i) (A v i)

structure Course (m) : Prop where
  tile : T.Pairable
  zero : T.axis 0 = none
  poles (u) : T.Has u → (∃ r, q.Signed (h u) (A u) m r) ∧ T.z u = q.z (h u) (A u)
  still : ∀ u v, Step u v 0 → T.Has u → h v = h u ∧ A v = A u
  plain (j) : ∀ᶠ i in s.U.f, (Y j i).Plain
  hop (j) : q.Hopped T h A m j.succ (x j)

variable {q T h A x}

namespace Course
variable (w : q.Course T h A x m)
include w

theorem mobile (v : q.Rink) {j} {y : Button M (Y j)} {e : P.Note} {d}
    (k : q.Earns y d (R.pull e.a))
    (moves : ∀ u t, Step u t j.succ → T.Has u →
      h t = h u + d ∧ Later s (A u) (Y j) (A t) m) :
    (q.race T h A x).Job (q.cash m) j.succ y (some e) := by
  intro u t st hu
  obtain ⟨⟨_,z⟩,e₁⟩ := w.poles u hu
  obtain ⟨⟨_,z'⟩,e₂⟩ := w.poles t (Canal.Pumps.adv st.edge hu)
  obtain ⟨a,l⟩ := moves u t st hu
  rw [e₁,e₂]
  dsimp only [race]
  rw [a] at z' ⊢
  exact z.work l (w.plain j) z' v k

theorem static :
    (q.race T h A x).Job (q.cash m) 0 ((q.race T h A x).x 0) none := by
  intro u t st hu
  obtain ⟨a,b⟩ := w.still _ _ st hu
  dsimp only [race]
  erw [a,b,Works]
  intro c d _ _
  unfold Cash.pays
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Pi.sub_apply]
  rw [sub_eq_zero.mpr,zero_div]
  exact bald_price q _ _

theorem ready (v : q.Rink) : (q.race T h A x).Ready (q.cash m) where
  tile := w.tile
  shelf u hu := by
    obtain ⟨⟨_,z⟩,e⟩ := w.poles u hu
    rw [e]; exact shelf_to_road R (z.shelved v)
  rank := Fin.cases (Eventually.of_forall fun i => (M.bench i).rank_unit)
    (fun j => by obtain ⟨_,_,_,k,_⟩ := w.hop j; exact k.earns.rank)
  job := Fin.cases (w.zero.symm ▸ w.static) (fun j => by
    obtain ⟨_,_,e,k,l⟩ := w.hop j
    rw [e]; exact w.mobile v k.earns l)
  raises := by
    refine Fin.cases ?_ ?_
    · intro e up
      rw [w.zero] at up
      cases e with
      | some => contradiction
      | none => exact ⟨(q.race T h A x).x 0, Eventually.of_forall fun i =>
          ⟨(M.bench i).rank_unit,(M.bench i).rank_unit,fun _ _ _ => le_rfl⟩, w.static⟩
    intro j e up
    obtain ⟨d,_,a,k,l⟩ := w.hop j
    rw [a] at up
    cases e with
    | none => contradiction
    | some e =>
      change P.Up ⊤ d e at up
      obtain ⟨y,b,g⟩ := k.raises e.a (up.x ▸ up.plays.live) up.le
      exact ⟨y,b,w.mobile v g l⟩

theorem cats :
    ∀ᶠ i in s.U.f, ∀ j u v, Step u v j → T.Has u →
      CatWords (A u i) (Band.gains Y j i) (A v i) := by
  apply eventually_all.mpr
  refine Fin.cases ?_ ?_
  · exact Eventually.of_forall fun _ u v st hu => by
      rw [(w.still _ _ st hu).2]
      exact ⟨Finset.disjoint_empty_right _,Finset.union_empty _⟩
  intro j
  iterate 4
    apply eventually_all.mpr
    intro
  rename_i u v st hu
  obtain ⟨_,_,_,_,k⟩ := w.hop j
  obtain ⟨_,d,e⟩ := k _ _ st hu
  filter_upwards [d.disj,e] with i di ei using ⟨di,ei.symm⟩

variable {E : Battery M} {f : ∀ j, StepOp (Y j) E}

theorem clean [Pillar.Kit.{1}] (v : q.Rink) (play : Plays s f x) {k} (hk : T.At k) :
    Small s p m (fun i =>
      Cube.gap _ (fun u t e => (sled f e.step.choose).spin p i (A u i) (A t i))
        (fun u => amp (q.polar (h u) (A u) (T.a u)) E i)
        (fun u => amp (q.polar (h u) (A u) (addC (T.a u) T.W)) E i) k) := by
  apply small_of_raw v.toValid
  let d := q.race T h A x
  let r : d.Mixing := fun i => ⟨E i,fun j => (sled f j).val i⟩
  have a : d.Active s.U r d.x := plays_sled play
  refine (w.ready v).clean a hk ?_
  filter_upwards [plays_sled play,w.cats] with i pp cat
  intro _
  exact Fire.bolt_local pp _ (b := M.book i) (A := fun u => A u i)
    (fun u _ => ⟨_,valid_inventory _ _,le_refl _⟩)
    (fun st g => cat _ _ _ st (le_trans hk g))

end Course

end
end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
