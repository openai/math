module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pod
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Fleet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Station fleet for a pod response

For each low slot and its matched high slot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep

open Analysis.Langlands
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack


variable {K : Type} [NormedField K]

lemma reads_ne_zero {a : Pad K} (h : a.Valid) {phase : PhaseBase K} {c : K}
    {k : ℕ} {θ : Fin a.digits → K} (g : Reads a phase c θ k) : c ≠ 0 := by
  intro q
  obtain ⟨hk,e,r⟩ := g
  let u : Fin a.radix := ⟨1,h.radix.one_lt⟩
  let v : Fin a.radix := ⟨0,h.radix.pos⟩
  let W := fun i : Fin a.layers => if i.val = k then e.symm (fun _ => u) else e.symm (fun _ => v)
  have t := r W (fun _ => e.symm (fun _ => v))
    (fun i h => ite_eq_right h.ne) ⟨0,h.digits⟩
  simp [W,q,u,v,cell] at t
  have a₂ : 2 ≤ (a.radix:ℝ) := by exact_mod_cast h.radix.two_le
  have p : 0 < (a.radix:ℝ) := by linarith
  rw [(AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
    rw [abs_of_pos (by positivity),abs_one,one_div]; exact inv_anti₀ (by norm_num) a₂),
    abs_of_pos (by positivity), ← exp_log p, ← exp_neg, Pad.tol, Pad.g, exp_le_exp] at t
  linarith [log_pos (by linarith : 1 < (a.radix:ℝ)),h.margin]

variable {N : ℕ} [NeZero N] [Scope] [Clock]

section
variable [Tick]

omit [NeZero N] in
private lemma lower {T : ℝ} {m : Map} (g : m.Good T)
    (i : Fin N) (u : Row) (L : Mill) :
    m.mass * mass m.station ≤ tonnage L (m.lo i u) (m.hi i u) m.station := by
  rw [mass, ← Finset.sum_attach,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  change m.mass * (log p.val.val / p.val.val) ≤ _
  rw [← omega_shot .low]
  change _ ≤ L.D.factor * 1 * m.mass * omega (shot .low p) / (m.hi i u).w
  have h := g.hi i u
  have := omega_pos (shot .low p)
  have := g.fee
  refine le_trans ?_ (le_div_self (by have := L.D.pos; positivity) h.wp (by linarith [h.ws]))
  gcongr
  rw [mul_one]
  exact le_mul_of_one_le_left (by linarith) L.D.ge

omit [NormedField K] in
private lemma cheap {T : ℝ} {m : Map} (g : m.Good T)
    (i : Fin N) (u : Row) {L : Mill} {a : Pad K} (d : Deck L a) (k : Fin N → ℕ) :
    |(m.pod d k).tank (m.lo i u)| ≤ 4 * exp N := by
  obtain ⟨⟨⟨j,s⟩,b⟩,_,e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => ((m.pod d k).band i).other (m.pod d k).side)
  rw [Recipe.tank,Recipe.crest,e]
  change |(1+1)*(exp (m.lo i u).t * 1 + exp (m.lo j (s,b)).t * 1)| ≤ _
  rw [abs_of_pos (by positivity)]
  linarith [exp_le_exp.mpr (g.loc i u).2,exp_le_exp.mpr (g.loc j (s,b)).2]

end

variable {phase : PhaseBase K} {s : Seq K}
  {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} {d : ∀ [Tick], Deck L a}

lemma fleet (c : Course T phase s N a m) (g : Enabled T phase s d)
    (k : ∀ [Tick], Fin N → ℕ) (i : ∀ [Tick], Fin N) (r : ∀ [Tick], Row) :
    Fleet (m.pod d k) (m.lo i r) (m.hi i r) m.station where
  many := by
    pulse [c.good] with h
    apply Finset.nonempty_iff_ne_empty.mpr
    intro e; have := h.weight; simp [e,mass] at this
  side := rfl
  apart := by
    pulse [c.good] with h
    refine ⟨((i,r.1),r.2),?_⟩
    rintro ⟨⟨j,v⟩,u⟩ ne
    exact h.disjoint j i (v,u) r (fun eq => ne (congrArg (fun x => ((x.1,x.2.1),x.2.2)) eq))
  apart' := by
    pulse [c.good,c.ample N] with h t
    rintro ⟨⟨j,v⟩,u⟩; exact h.apart i j r (v,u) t
  shots := by
    pulse [c.station,g.good] with v h
    exact ⟨fun p => ⟨(h _ (v p.property)).1,Nat.zero_lt_one⟩,Subtype.val_injective⟩
  ferry p hp := by
    have l := (g.bench (c.lo i r)).1
    refine ⟨g.works,l, (g.bench (c.hi i r)).2,?_,?_⟩
    · pulse [c.station,c.valid,c.keys,hp,g.good] with v a q hp g
      obtain ⟨θ,t⟩ := q 0 a.layers
      obtain ⟨e,f⟩ := g _ (v hp)
      refine ⟨⟨rfl,rfl,⟨e,Nat.zero_lt_one⟩,rfl⟩,?_⟩
      simpa [shot,ferryboat] using f (reads_ne_zero a (t.reads p hp))
    suffices e : glim (ferryboat (m.lo i r) (m.hi i r) p).error =
        |glim (m.z - log p.val)| * glim (m.lo i r).w⁻¹ by
      rw [e]; exact (c.match' p hp).abs.mul_moderate l.width
    pulse
    rw [Lane.error]
    simp [Band.gap,div_eq_mul_inv]
  tank := by
    refine ((limited_std (4 * exp N)).moderate.mul_negligible c.purse).mono (leO_of_abs_le ?_)
    pulse [c.good] with h
    have lo := lower h i r L
    have p := mul_pos (one_pos.trans_le h.fee) h.weight
    rw [abs_div,abs_of_pos (p.trans_le lo),← div_eq_mul_inv]
    exact (div_le_div₀ (by positivity) (cheap h i r d k) p lo).trans (le_abs_self _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
