module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Spread
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Bridge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Path
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Hinge
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Amplification along a fan

The PSH observable is the excess of joining n shifted endpoints, after
paying n long fares at slope 1/n (including a small tolerance per fare)
and charging the contact tax. On an annulus we vary the branch times from
their given values towards simultaneous time 1. At the center the excess
is high enough (tight spread). On the outer collar (decreasing times) the
excess is nonpositive by the hinge budget. Thus there's an inner sample
(all times near 1) with almost nonnegative excess. Here the hinge budget
again, now via joining the time-3 probes, yields recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine ArithmeticIntersections Mixed
variable {p : Nat.Primes}
variable {X : Type} [Lattice X] [Ranked X] [BT X]
variable {V β a M E : ℝ}

variable {w : Cp p} {f : Fan p} {d : ℝ} {n : ℕ} {U : Set (Paper p)}
         {I : Ink p X} {R : AinfC p → ℝ → X}

private lemma ink_stack (h : InkOK I) (ho : IsOpen U)
    {T : Ground p → ℕ → X} (ht : ∀ i < n, I U (fun z => T z i)) (x : X) :
    I U (fun z => stack x (T z) n) := by
  induction n with
  | zero => exact h.const _ ho
  | succ n ih =>
    exact h.sup ho (ih (fun i hi => ht i (by omega))) (ht n (by omega))

private lemma excess_wpsh {u y} (b : Bridge w f d n a U u y)
    (h : InkOK I) (hr : Draws I R) (hb : 0 < β) (ht : 0 ≤ d*M) (x : X) :
    WPSHOn U (fun z => excess V β a M E x (u z) (fun i t => R (y z i) (d*t)) n) := by
  simp only [excess,gain,div_eq_inv_mul,sub_eq_add_neg]
  refine (((WPSHOn.add ?_ (harmOn_const _).wpshOn).const_mul (by positivity)).add
    (harmOn_const _).wpshOn).add ?_
  · apply h.rank b.isOpen
    refine ink_stack h b.isOpen (fun i hi => h.shift _ b.isOpen ?_) _
    exact hr b.isOpen (b.path hi) (harmOn_const _) fun _ _ => ⟨ht,le_rfl⟩
  · exact (HarmOn.sum fun i _ => (b.harm i).const_mul _).wpshOn

private lemma parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : ℝ), 2 ≤ n ∧ 0 < a ∧ a < 1 ∧ n * a = 1 ∧ 3*a ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (3/ε))
  obtain ⟨h1,h3⟩ := max_lt_iff.mp hn
  have hpos := zero_lt_one.trans h1
  refine ⟨n, (n:ℝ)⁻¹, ?_, inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ h1,
    mul_inv_cancel₀ hpos.ne', ?_⟩
  · exact_mod_cast h1
  rw [←div_eq_mul_inv, div_le_iff₀' hpos]
  exact ((div_lt_iff₀ hε).mp h3).le

theorem spread : SpreadAPI where
  recover {p Λ C i d f} hi hf ε hε := by
    obtain ⟨n,a,hn,ha,ha',hna,haε⟩ := parameters ε hε
    obtain ⟨U,u,y,b⟩ := hf.bridge n ha
    obtain ⟨δ,hδ,hamp⟩ := b.amplify (half_pos hε)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let E := δ / 4 / n
    have hE : n*E = δ/4 := mul_div_cancel₀ _ hn0.ne'
    obtain ⟨M,hM,hl⟩ := exists_long ha ha' (by unfold E; positivity : 0 < E)
    refine ⟨δ,hδ,?_⟩
    intro X _ _ _ I o r R V β hink hr hs
    let B t := R f.base (d*t)
    let Y z j t := R (y z j) (d*t)
    let g z := excess V β a M E (B 0) (u z) (Y z) n
    have h0 : B 0 = o := by simp [B,hr.zero hf.root]
    have hat t (ht : 0 < t) : B t = r i (d*t) :=
      hr.atDepth hf.root hi (mul_pos hf.pos ht) (by rw [hf.center,dist_self]; positivity)
    have hb : Hinge V β B := hs.hinge hf.root
    have hy z (hz : pt z ∈ U) j (hj : j < n) : Hinge V β (Y z j) :=
      hs.hinge ((b.path hj).root hz)
    have hc z (hz : pt z ∈ U) j (hj : j < n) t (ht : 0 < t) (ht' : t ≤ u z j) :
        Y z j t = B t := by
      rw [hat t ht]
      refine hr.atDepth ((b.path hj).root hz) hi (mul_pos hf.pos ht) ?_
      rw [b.depth hz hj,Real.exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left ht' hf.pos.le

    have hp : WPSHOn U g :=
      excess_wpsh b hink hr.draws hs.pos (mul_pos hf.pos hM).le _
    have h1 : -δ < g 1 := by
      unfold g Y
      rw [h0,b.start,b.tips]
      refine lt_of_lt_of_le ?_ (excess_center hf hs hδ.le hn hM ha.le hna)
      linarith only [hE,hδ]
    have ha2 : 1+a ≤ 2 := by linarith only [ha']
    have hout z (hz : pt z ∈ U) (hu : Antitone (u z)) : g z ≤ 0 := by
      refine excess_nonpos hs.pos hl ha.le hna hu ?_ hb (hy z hz)
        (fun j hj => hc z hz j hj _ (b.bounds hz hj).1 le_rfl)
      exact fun j hj => ⟨(b.bounds hz hj).1.le,
        ((b.bounds hz hj).2.trans ha2).trans (by norm_num)⟩
    obtain ⟨z,hz,hbig,hg⟩ := hamp hp h1 hout

    have he : B 1 = r i d := by rw [hat _ zero_lt_one,mul_one]
    rw [←he, ←h0]
    refine excess_catch hs.pos hl hna (u := u z) (fun _ hj => (b.bounds hz hj).2)
      hb (hy z hz) (fun j hj => hc z hz j hj _ zero_lt_one (hbig j)) ?_ ?_
    · intro j hj
      refine ⟨_,_,(b.path hj).root hz,⟨le_mul_of_one_le_right hf.pos.le (hbig j),?_⟩,
        b.depth hz hj,?_⟩
      · rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((b.bounds hz hj).2.trans ha2) hf.pos.le
      · rw [mul_comm 3]
    · change 3*a/2 ≤ ε + g z
      linarith only [haε,hg]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
