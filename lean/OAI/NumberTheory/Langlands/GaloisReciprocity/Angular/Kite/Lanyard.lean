module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Sail
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Packing shear estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


namespace Kite
variable {M : Mission} {L : Stage M} {D m : ℕ} {T : ℝ}
variable {p : (tempo M D m T).Plan}
    {w : (Frame.tiles L D m T).Paint p} {y : YKit M.r}
variable (d : Kite L.F L.C w y (circle p.N))

private lemma bulky {c : Tempo} (hc : c.Big) {A B : Alphabet}
    (ha : bulk A ≤ exp c.T ^ 2) (hb : bulk B ≤ exp c.T ^ 2) :
    bulk (A.prod B) ≤ exp c.T ^ 3 := by
  rw [bulk_lab]
  tropical [bulk_nonneg A,bulk_nonneg B,ha,hb,hc.stock]

include d in
private lemma few {x : Z p.N p.J}
    (hx : ∀ i, Sensor.Few (x i)) :
    Pos.SmallZ (tempo M D m T).L x := by
  intro i
  obtain ⟨a,ha,h⟩ := hx i
  refine ⟨a,?_,h⟩
  have h1 := d.jig.big
  have ha' : |(a:ℝ)| ≤ 10 := by exact_mod_cast ha
  tropical [ha', h1.stock, exp_le_exp.mpr h1.L_top]

variable (h : d.Solo)
include h

private lemma bar_diff (x z : d.tape) (hx : x.1 = z.1) (k : p.Swatches) (i) :
    ((d.bar k).get x : Z p.N p.J) i - ((d.bar k).get z : Z p.N p.J) i =
      (x.2 : ZMod p.N) - z.2 := by
  change d.encode x.2 i - Pos.trace (dye k x.1) i -
    (d.encode z.2 i - Pos.trace (dye k z.1) i) = _
  rw [h.single,h.single,hx,sub_sub_sub_cancel_right]


variable [Noise.Channels]

lemma stable (t k) :
    d.sensor.Stable (tempo M D m T).k T (d.buzz t k) where
  motion {C} x z hw small := by
    rw [dist_comm]
    have hs := d.buzz_sounds t k
    refine d.jig.pack_dist (hs.run d.jig.climate z) (hs.run d.jig.climate x)
      ((d.noise.stable_z t).close _ _ _ ?_) ?_ le_rfl
    · have h0 : Usual (exp (-5*T))
          (fun a ↦ Sensor.Few (((z.get a).2 : ZMod p.N) - (x.get a).2)) := by
        rwa [Usual, ← Nat.card_coe_set_eq]
      refine h0.imp fun a ha ↦ d.few fun i ↦ ?_
      rw [Pi.sub_apply,d.bar_diff h _ _ (hw a).symm]
      exact ha
    · change bulk p.cycles ≤ _
      tropical [d.jig.cycle_huge,d.jig.big.stock]
  shear A ha {C} x z o hwa small := by
    dsimp only
    rw [dist_comm, ← h.u]
    have hs := (d.buzz_sounds t k).leftStack d.jig.climate A d.jig.u_pos.le
    refine le_trans ?_ d.jig.pack_fee
    refine d.jig.fast (hs.run d.jig.climate z) (hs.run d.jig.climate x) ?_ ?_
    · let f (a) := (d.bar k).get (z.get a).1
      let g (a) := (d.bar k).get (x.get a).1
      let aux (a) := (x.get a).2
      have hf := (d.noise.stable_z t).close_offset aux f g (fun a _ ↦ o a)
        0 (Usual.of_all fun a ↦ d.few fun i ↦ by
          dsimp only [f,g,aux]
          rw [Pi.sub_apply,Pi.sub_apply,d.bar_diff h _ _ (hwa a).1.symm]
          exact small a)
      rw [add_zero] at hf
      simp_rw [show ∀ a, (z.get a).2 = aux a from fun a ↦ (hwa a).2.symm]
      exact hf
    · refine bulky (A := A) (B := p.cycles) d.jig.big ?_ d.jig.cycle_huge
      exact ha.trans (by change exp (tempo M D m T).T ≤ _; tropical [d.jig.big.stock])

omit h

/-- Key with a small Gaussian integer lift. -/
def Short (k : p.Swatches) : Prop :=
  ∃ g : Fin D → GaussianInt, (∀ l, ‖(g l : ℂ)‖ ≤ exp (tempo M D m T).L) ∧
    ∀ l, (k l : Tint p.N) = reduceTint p.N (g l)

def slide (k : p.Swatches) : Equiv.Perm (p.mask.prod p.mask) :=
  steer fun a ↦ Equiv.addRight (dye k a)


private lemma sheet {k : p.Swatches} (hk : Short k) (r : p.Swatches) :
    let x := stack (d.burst false r) (d.burst true r)
    dist x (rename (slide k) x) ≤ (tempo M D m T).k / √T := by
  dsimp only
  obtain ⟨g,hg,he⟩ := hk
  have s := (d.burst_sounds false r).prod d.jig.climate (d.burst_sounds true r)
  apply le_trans _ d.jig.pack_fee
  refine d.jig.fast s (s.rename d.jig.climate (slide k)) ?_
    (bulky (A := p.mask) (B := p.mask) d.jig.big d.jig.mask_huge d.jig.mask_huge)
  refine d.noise.shear_w g hg (fun x : p.mask.prod p.mask ↦ dye r x.1) (fun x ↦ dye r x.2)
    (fun x ↦ dye r ((x.2 : W p.N D p.J) + dye k x.1)) ?_
  intro x l j
  refine ⟨0, by simp; positivity, ?_⟩
  rw [map_add,add_sub_cancel_left, ← dye_mul,mul_comm r,dye_mul]
  let z := dye r x.1
  change (k l : Tint p.N) * z l j - reduceTint _ (g l) * z l j = _
  rw [he,sub_self]
  simp

include h

omit [Noise.Channels] in
private lemma few_slide (k r : p.Swatches) (x y z : d.tape)
    (hw : (y.1 : W p.N D p.J) + dye k x.1 = z.1)
    (hv : Sensor.Few ((z.2 : ZMod p.N) - y.2 - x.2)) :
    Pos.SmallZ (tempo M D m T).L
      (((d.bar r).get z : Z p.N p.J) - (d.bar r).get y - (d.bar (k*r)).get x) := by
  refine d.few fun i ↦ ?_
  change Sensor.Few
    ((d.encode z.2 - Pos.trace (dye r z.1) -
      (d.encode y.2 - Pos.trace (dye r y.1)) -
      (d.encode x.2 - Pos.trace (dye (k*r) x.1))) i)
  rw [← hw,map_add,trace_add,mul_comm k,dye_mul]
  simp only [Pi.sub_apply,Pi.add_apply,h.single]
  convert hv using 1
  abel

lemma buzz_slide (k r : p.Swatches) {B : Alphabet} (x z : Port (d.tape.prod d.tape) B)
    (hw : ∀ a, (x.get a).1 = (z.get a).1 ∧
      ((x.get a).2.1 : W p.N D p.J) + dye k (x.get a).1.1 = (z.get a).2.1)
    (hv : ∀ a, Sensor.Few (((z.get a).2.2 : ZMod p.N) - (x.get a).2.2 - (x.get a).1.2)) :
    let u := stack (d.buzz false (k*r)) (d.buzz true r)
    dist (L.S.run x u) (L.S.run z u) ≤ (tempo M D m T).k / √T := by
  dsimp only
  apply le_trans _ d.jig.pack_fee
  have s := (d.buzz_sounds false (k*r)).prod d.jig.climate (d.buzz_sounds true r)
  refine d.jig.fast (s.run d.jig.climate x) (s.run d.jig.climate z) ?_
    (bulky (A := p.cycles) (B := p.cycles) d.jig.big d.jig.cycle_huge d.jig.cycle_huge)
  simp_rw [show ∀ a, (z.get a).1 = (x.get a).1 from fun a ↦ (hw a).1.symm]
  exact d.noise.shear_z
    (fun a ↦ (d.bar (k*r)).get (x.get a).1)
    (fun a ↦ (d.bar r).get (x.get a).2)
    (fun a ↦ (d.bar r).get (z.get a).2)
    (fun a ↦ d.few_slide h _ _ _ _ _ (hw a).2 (hv a))

lemma shears {k : p.Swatches} (hk : Short k) :
    d.sensor.Shears (tempo M D m T).k T s b k := by
  have shift t :
      let a := stack (L.C.thermal p.mask t) (L.C.thermal p.mask t)
      rename (slide k) a = a := by
    dsimp only
    rw [stack_thermal d.jig.climate,rename_thermal d.jig.climate]
  refine ⟨slide k, ?_, shift _, shift _, ?_⟩
  · dsimp only [sensor,beacon]
    rw [← d.jig.echo_stack, rename, ← d.jig.echo_run]
    exact d.jig.dist_echo fun _ ↦ d.sheet hk _
  · intro i B x z hw hv
    let r := (w.packet _ _ i).β
    intro a
    change dist (L.S.run x (stack _ (d.buzz true (1*r)))) (L.S.run z (stack _ (d.buzz true (1*r)))) ≤ _
    rw [one_mul]
    refine d.buzz_slide h k r x z (fun u ↦ ?_) hv
    obtain ⟨h1,h2⟩ := hw u
    have hl := congrArg Prod.fst h2
    have hr := congrArg Prod.snd h2
    exact ⟨Prod.ext hl h1,hr⟩

end Kite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
