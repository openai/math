module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.SignalBurst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Relay
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic

/-! Producing capsules. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code Matrix
open scoped Ac Space
set_option autoImplicit false

namespace Signal

variable [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws]


variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X Y : C}


open Recording Press
variable [Tensor C] {A E : C}

structure Portico (X Y : C) where
  a : Grid Half X
  b : Grid Half Y
  c : Grid Addr (X ⊗ₒ Y)
  joint : Joint a b c

namespace Portico

variable (q : Portico X Y)
abbrev dbl (X : C) := bipro (fun _ : Bool => X)

@[instance_reducible] def pennant : Pennant (dbl X ⊗ₒ Y) (X ⊗ₒ Y) where
  on := ((tRight Y).mapBipro (biproData _)).toOn
  g := q.c

@[instance_reducible] def capsule : Capsule P C where
  left := dbl X
  right := Y
  layers := Layers.two q.pennant.enter q.pennant.leave
  lease := Bool.rec q.pennant.redTile.lease q.pennant.greenTile.lease

section
omit [Division] [Phases] [TorsionData] [TorsionLaws] [PhaseLaws] [UnaryLaws] [Abel C] [Measured C]

lemma mark_box (f g) : q.c.mark (box f g) = q.a.mark f ⊗ₐ q.b.mark g := by
  have h := q.joint 0 f g
  rw [show (0 : Addr) ∘ Sum.inl = 0 from rfl,show (0 : Addr) ∘ Sum.inr = 0 from rfl] at h
  simpa [Grid.move] using h

lemma shift (r) : q.c.shift r =
    q.a.shift (r ∘ Sum.inl) ⊗ₐ q.b.shift (r ∘ Sum.inr) := by
  have : box (1 : Half → K0) (1 : Half → K0) = 1 := funext fun _ => one_mul _
  simpa [this] using q.joint r 1 1

end


abbrev Boxes := Bool × Bool × Fin 4

omit [TorsionLaws] [Abel C] [Measured C] in
lemma boxes : ∃ (l : Boxes → Mor (dbl X) (dbl X)) (r : Boxes → Mor Y Y),
    q.pennant.relay = ∑ k, l k ⊗ₐ r k := by
  choose f g h using pass_box
  refine ⟨fun (i,j,k) => bipro.proj (fun _ => X) i ≫ₐ q.a.mark (f i j k) ≫ₐ bipro.incl (fun _ => X) j,
    fun (i,j,k) => q.b.mark (g i j k), ?_⟩
  rw [Pennant.relay_eq]
  simp only [Fintype.sum_prod_type,h,map_sum,Mor.sum_seq,Mor.seq_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  change bipro.proj (fun _ => X) i ▷ₐ Y ≫ₐ q.c.mark _ ≫ₐ bipro.incl (fun _ => X) j ▷ₐ Y = _
  rw [q.mark_box,tMap_seq_tMap,tMap_seq_tMap,Mor.aid_seq,Mor.seq_aid]

lemma test {δ} (hδ : 0 < δ) : q.capsule.Test δ (Fintype.card Boxes) := by
  have h : 1 ≤ (Fintype.card Boxes : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨l,r,hb⟩ := q.boxes
  refine ⟨q.capsule.room Unit, fun _ _ => q.pennant.relay, ⟨?_,?_⟩,
    ⟨Boxes,inferInstance,fun k _ => l k,fun k _ => r k,le_rfl,?_⟩, fun _ _ => ?_⟩

  · exact fun _ => le_mul_of_one_le_left ((len C).nonneg _) h
  · exact fun _ => le_mul_of_one_le_left ((len C).nonneg _) h
  · funext _ _
    simpa [Finset.sum_apply] using! hb
  · change (len C).sbDist q.pennant.enter.range q.pennant.relay.ker ≤ _
    rw [Pennant.ker_relay]
    simpa [Length.sbDist] using! mul_nonneg hδ.le ((len C).nonneg (dbl X ⊗ₒ Y))


section

omit [Measured C]

variable {d : ℕ} (hd : 2 < d)
include hd

lemma offers {z : Probe} (h : z.1 + z.2 = 1)
    (e : Module.Basis (Fin d) K0 (code d 0)) {pre : Burst P (dbl X ⊗ₒ Y) d}
    (he : ∀ i j s, bipro.incl (fun _ : Bool => X) i ▷ₐ Y ≫ₐ pre.pulse j s =
      (e j).val s • q.c.shift (hi.adr z s) ≫ₐ bipro.incl (fun _ : Bool => X) i ▷ₐ Y) :
    q.capsule.Offers z pre := by
  rintro (_|_)
  · exact q.pennant.offers_lo h hd ⟨e,he⟩
  · exact q.pennant.offers_hi h hd ⟨e,he⟩

variable [SpaceTensor C] (e : Module.Basis (Fin d) K0 (code d 0))
include e

lemma left : ∃ pre : Burst P (dbl X) d, q.capsule.Offers (1,0) (pre.map (tRight _)) := by
  refine ⟨⟨fun j s => bipro.map (fun _ =>
    (e j).val s • q.a.shift (hi.adr (1,0) s ∘ Sum.inl))⟩,
    q.offers hd (by rfl) e (fun i j s => ?_)⟩
  have hz : hi.adr (1,0) s ∘ Sum.inr = 0 := by funext; simp [Badge.adr,hi,v]
  rw [q.shift,hz,Grid.shift_zero,← Space.smul_seq,← smul_tMap]
  change _ ≫ₐ bipro.map _ ▷ₐ Y = _
  rw [tMap_seq_tMap,tMap_seq_tMap,bipro.incl_map]


lemma right : ∃ pre : Burst P Y d, q.capsule.Offers (0,1) (pre.map (tLeft _)) := by
  refine ⟨⟨fun j s => (e j).val s • q.b.shift (hi.adr (0,1) s ∘ Sum.inr)⟩,
    q.offers hd (by rfl) e (fun i j s => ?_)⟩
  have hz : hi.adr (0,1) s ∘ Sum.inl = 0 := by funext; simp [Badge.adr,hi,v]
  rw [q.shift,hz,Grid.shift_zero,← Space.smul_seq,← tMap_smul]
  change _ ≫ₐ dbl X ◁ₐ _ = _
  rw [tMap_seq_tMap,tMap_seq_tMap]; simp

end

variable [SpaceTensor C] {W : Bank C}

private def basis (d : ℕ) (hd : 2 < d) : Module.Basis (Fin d) K0 (code d 0) :=
  Module.finBasisOfFinrankEq _ _ (by rw [UnaryLaws.finrank (by omega),Int.toNat_natCast])

lemma good (hx : 0 < len C X) (hy : 0 < len C Y) (hc : W.backs q.c) :
    q.capsule.Good W.signs where
  left_pos := by simpa [capsule,dbl,Length.apply_bipro] using hx
  right_pos := hy
  valid := Layers.valid_two ⟨q.pennant.monic,q.pennant.seq,q.pennant.epic⟩
  half b := by
    cases b <;> change len C (X ⊗ₒ Y) = len C (dbl X ⊗ₒ Y)/2
    all_goals rw [q.pennant.length]; ring
  split b := by
    cases b
    · exact ⟨aid _,Mor.aid_seq _⟩
    · exact q.pennant.split_leave

  signs b := by
    cases b
    · exact W.signs_lease (a:=q.pennant.redTile) hc
    · exact W.signs_lease (a:=q.pennant.greenTile) hc
  price b x y := by
    cases b
    · simpa [award] using! lo_q (x,y)
    · exact hi_q _
  left := (Filter.eventually_gt_atTop 2).mono (fun d h => q.left h (basis d h))
  right := (Filter.eventually_gt_atTop 2).mono (fun d h => q.right h (basis d h))

end Portico

end Signal

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
