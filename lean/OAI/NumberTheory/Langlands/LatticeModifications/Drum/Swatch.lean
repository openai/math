module

public import OAI.NumberTheory.Langlands.LatticeModifications.OrthoTint
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.DrumRank
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalExaminer

/-!
# Peeling one score

At one tape position, hold all scores but one constant. The applied
Examiners are common across poses, other scores and target fees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drum

open CategoryTheory.Langlands
open scoped Ac
open Lab

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  (v : Vocalist R p C)

def swatch (d : Drum S I) (r : Station I l y) (D : Vox R p C) (P : Reserve)
    (A : Badges) (t : d.Tape A) (i : I) (x : r.poses A i)
    (s : Badge → ℝ) : D.cuts (d.lab r R P A t i) :=
  d.cut (r.tip (-s)) D P A t i x

variable (d : Drum S I) (r : Station I l y) (P : Reserve)
  (A : Badges) (t : d.Tape A) (i : I)

private theorem prod_mono {a b : Lab K}
    {x x' : v.vox.cuts a} {y y' : v.vox.cuts b} (hx : x ≤ x') (hy : y ≤ y') :
    v.vox.weave.mul x y ≤ v.vox.weave.mul x' y' :=
  (v.rep.fiber.tensIso a b).sub.monotone (Sb.tensor_mono hx hy)

lemma swatch_anti {s s' : Badge → ℝ} (h : ∀ b ∈ A, s b ≤ s' b)
    (x : r.poses A i) :
    d.swatch r v.vox P A t i x s' ≤ d.swatch r v.vox P A t i x s := by
  unfold swatch
  induction t with
  | cons n t ih => exact prod_mono v le_rfl ih
  | nil =>
    erw [cut_nil, cut_nil, Station.cut_eq, Station.cut_eq]
    have ha {a b : Lab K} (e : Gate a b) : Monotone (v.vox.weave.act e) :=
      (v.rep.fiber.gate e).sub.monotone
    refine v.vox.weave.mono_weave (prod_mono v) ha _ ?_
    rintro ⟨b,_ | _⟩
    · exact v.vox.leaf_antitone _ _ (sub_le_sub_left (neg_le_neg (h _ b.2)) _)
    · exact le_rfl

variable {v}

private lemma send {a b : Lab K} {m : Micro} {e : Examiner m (v.vox.wire a)}
    {x : ℝ → v.vox.cuts a} (h : e.Stamp x) (g : Gate a b) :
    (e.push (v.rep.gate g)).Stamp (fun u => v.vox.weave.act g (x u)) := by
  change Examiner.Stamp _ (fun u => (v.rep.fiber.gate g).sub (x u))
  rw [KitRep.fiber_gate]
  exact h.push _

private lemma tack [Subsingleton (Eval C)] {a b : Lab K} {m : Micro}
    {e : Examiner m (v.vox.wire a)}
    {x : ℝ → v.vox.cuts a} (h : e.Stamp x) (y : v.vox.cuts b) :
    ((e.tensor (v.vox.wire b)).push (v.rep.tensIso a b)).Stamp
      (fun u => v.vox.weave.mul (x u) y) := by
  change Examiner.Stamp _ (fun u => (v.rep.fiber.tensIso _ _).sub ((x u).tensor y))
  rw [KitRep.fiber_tensIso]
  exact (h.tensor y).push _

lemma state_examiner [BT.AptAPI.{0}] (hv : v.Valid)
    {b : Badge} (hb : b ∈ A)
    (ha : v.vox.OnAir S.chassis (r.x b) (r.micro i b))
    (hm : 2 ≤ (r.micro i b).lg)
    {S₀ : S.chassis.Songs p (r.micro i b) none} (hs : S₀.Clear) :
    ∃ e : Examiner (r.micro i b) (v.vox.wire (d.lab r R P A t i)),
      ∀ x : r.poses A i, (r.joints A i x ⟨b,hb⟩ none).Clear →
      ∀ s, e.Stamp (fun u => d.swatch r v.vox P A t i x
        (Function.update s b (u - (r.s i).score b))) := by
  let := hv.scalar
  induction t with
  | cons n t ih =>
    obtain ⟨e,he⟩ := ih
    let L := d.lab r R P A t i
    let M := d.stamp r R i
    refine ⟨(((e.tensor (v.vox.wire M)).push (v.rep.tensIso L M)).push
      (v.rep.gate (.swap L M))), fun x hx s => ?_⟩

    have h := send (tack (he x hx s) (d.pin r v.vox i (x.pair ⟨_,n.2⟩) n)) (.swap L M)
    simp only [Weaver.act_swap] at h
    exact h
  | nil =>
    obtain ⟨e,he⟩ := hv.examiner ha hm (t := P.bits b) rfl hs
    let z : Sigil := (b, (r.lens i).zoom b)
    let B := (r.word A i).erase z
    have hz : z ∈ r.word A i := Badges.mem_withZoom.mpr ⟨hb,rfl⟩
    have cc : CatWords {z} B (r.word A i) :=
      ⟨by simp [B], by simpa [B] using Finset.insert_erase hz⟩
    let f := S.chassis.brocade R r.x (r.lens i).layer P
    let j := (stack.single f z).symm
    let g := stack.merge f cc
    refine ⟨((((e.push (v.rep.gate j)).tensor (v.vox.wire (stack f B))).push
      (v.rep.tensIso _ _)).push (v.rep.gate g)), fun x hx s => ?_⟩
    let row (u) := v.vox.signalCut r.x (r.lens i).layer P
      ((r.s i).tip (-Function.update s b (u - (r.s i).score b))) x
    let chi := v.vox.chip (r.x b) (P.bits b) (r.joints A i x ⟨b,hb⟩)
    have one (u) : row u z = chi u := by
      refine (v.vox.signalCut_eq _ _ _ _ _ _ (Finset.mem_image_of_mem _ hb)).trans ?_
      change chi ((r.s i).score b - -Function.update s b (u - _) b) = _
      rw [Function.update_self, sub_neg_eq_add, add_sub_cancel]

    let G := v.vox.weave.tuck (row 0) B
    have rest (u) : v.vox.weave.tuck (row u) B = G := by
      apply Weaver.tuck_congr
      intro w hw
      obtain ⟨hw,mem⟩ := Finset.mem_erase.mp hw
      obtain ⟨hw',he⟩ := Badges.mem_withZoom.mp mem
      have h : w.1 ≠ b := fun eq => hw (Prod.ext eq (he.symm.trans (congrArg _ eq)))
      have ht : w.1.slot ∈ A.slots := Finset.mem_image_of_mem _ hw'
      simp only [row, Vox.signalCut, dite_eq_left ht, Schedule.tip_score, Pi.sub_apply,
        Pi.neg_apply, Function.update_of_ne h]
      rfl
    change Examiner.Stamp _ (fun u => v.vox.weave.tuck (row u) (r.word A i))
    simp_rw [← v.vox.weave.tuck_merge _ cc, v.vox.weave.tuck_single, one, rest]
    exact send (tack (send (he _ hx) j) G) g

end OAI.NumberTheory.Langlands.LatticeModifications.Drum
