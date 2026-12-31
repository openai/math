module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Scores.Transverse

/-!
# Horizontal high-corner descent

Apply transverse descent at the favorable end of the horizontal
probe. Only ask for sufficiently high points for each seed. There
every finite side trip into the supplementary probe stays positive.
The fan allows reaching a pure width from either side.

Premise here: paired-arrow steps, both jointly monic and jointly
epic (different families fine), at high points of the fan. Intended
application: first Koszul arrows; last Koszul arrows (start the
box further back to land the last arrow at the same edge).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

def Poster.Pure (p : Poster x w) :=
  ∃ b : ℚ, 0 < b ∧ p.width = b • step x

variable {σ : Type} {d : Road x σ}

def Road.Good.poster (h : d.Good) (e : w.Seed) (p : d.Line)
    (u : d.opened w e p) : Poster x w :=
  ⟨e, d.f.obj p,h.yaw p,h.rank p,u⟩

open Probe (axis bundle)

variable {C : Ac.{0}} [Abel C] [Measured C]
  {T : Type} {s : Scores C T (Poster x w)}

def Warm (s : Scores C T (Poster x w)) (h : d.Good) (e : w.Seed) (p : d.Line) :=
  ∃ u, s.LowLoss (h.poster e p u)

namespace Last

section

variable {d : Road x (Option x.F)}

/-- Shift a fixed level by an amount of primary travel. -/
abbrev topAt (d : Road x (Option x.F)) (p : Option x.F → ℚ) (k : ℚ) :=
  bundle d.d (p + axis (none : Option x.F) k)

private def web (e : w.Seed) (p : Option x.F → ℚ) (k : ℚ) (i : x.F) :=
  (k + ∑ j, p j) * x.H i + (e.grain.width i + p (some i))

variable (e : w.Seed) (f : ∀ t, (d.f.obj t).val.tag.width = fan x t.level)
  (se : x.F.supports e.grain.width) (pos : ∀ i, 0 < x.H i)

include f se in
private theorem web_eq (p k) :
    (d.post w e (topAt d p k)).tag.width = x.F.extend (web e p k) := by
  change (0 + e.grain.width + _) = _
  rw [zero_add,f,fan,← se.extend_pack, ← map_add]
  congr 1
  funext i
  change e.grain.width i + (((∑ j, (p + axis (none : Option x.F) k) j) * x.H i) +
    (p + axis (none : Option x.F) k) (some i)) = _
  simp [web,Finset.sum_add_distrib,Probe.axis_single,Pi.single_apply]
  ring

include f pos se in
theorem top_open (p) :
    ∀ᶠ k in atTop, d.opened w e (topAt d p k) := by
  have g : ∀ᶠ k in atTop, ∀ i, 0 < web e p k i := by
    rw [eventually_all]
    intro i
    unfold web
    refine (eventually_gt_atTop
      ((-(e.grain.width i + p (some i))) / x.H i - ∑ j, p j)).mono fun _ t => ?_
    linarith only [(div_lt_iff₀ (pos i)).mp (sub_lt_iff_lt_add.mp t)]
  filter_upwards [g] with k h
  rw [Road.opened,web_eq e f se]
  exact extend_white h

private def spark (x : Pod S B) (e : w.Seed) (z : ℚ) (j : Option x.F) :=
  j.elim z (fun i => z * x.H i - e.grain.width i)

include pos in
private theorem sandwich (p : Option x.F → ℚ) :
    ∃ z z', spark x e z ≤ p ∧ p ≤ spark x e z' := by
  let q j := Option.elim j (p none)
    (fun i => (p (some i) + e.grain.width i) / x.H i)
  obtain ⟨z,h⟩ := (Set.finite_range q).bddBelow
  obtain ⟨z',h'⟩ := (Set.finite_range q).bddAbove
  refine ⟨z,z',?_ , ?_⟩
  · rintro (_|i)
    · exact h (Set.mem_range_self none)
    · exact sub_le_iff_le_add.mpr ((le_div_iff₀ (pos i)).mp (h (Set.mem_range_self (some i))))
  · rintro (_|i)
    · exact h' (Set.mem_range_self none)
    · exact le_sub_iff_add_le.mpr ((div_le_iff₀ (pos i)).mp (h' (Set.mem_range_self (some i))))

private theorem propagate (P : (Option x.F → ℚ) → Prop)
    (step : ∀ p i z, 0 ≤ z → P p → P (p + axis i z)) :
    Monotone P := by
  intro p q h hp
  have g (s : Finset (Option x.F)) :
      P (p + ∑ i ∈ s, axis i (q i - p i)) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s his ih =>
      rw [Finset.sum_insert his,add_comm (axis _ _), ← add_assoc]
      exact step _ _ _ (sub_nonneg.mpr (h i)) ih
  convert g Finset.univ using 1
  funext i
  simp only [Pi.add_apply,Finset.sum_apply, Probe.axis_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp

variable (h : d.Good)

def Steps (s : Scores C T (Poster x w)) (e : w.Seed) (h : d.Good) : Prop :=
  ∀ p i z, 0 ≤ z → ∀ᶠ k in atTop, ∀ u u',
    let a := h.poster e (topAt d p k) u
    let b := h.poster e (topAt d (p + axis i z) k) u'
    s.Up a b ∧ s.Onto a b

include f pos se in
theorem propagation (g : s.Good) (pure : ∀ p : Poster x w, p.Pure → s.pure p)
    (steps : Steps s e h) :
    ∀ p, ∀ᶠ k in atTop, Warm s h e (topAt d p k) := by
  have pure_tail (z : ℚ) : ∀ᶠ k in atTop, Warm s h e (topAt d (spark x e z) k) := by
    let b := ∑ i, spark x e z i
    filter_upwards [eventually_gt_atTop (-b-z),top_open e f se pos (spark x e z)] with k l u
    refine ⟨u,g.open_at (pure _ ⟨k+b+z,by linarith,?_⟩)⟩
    change (d.post w e (topAt d _ _)).tag.width = _
    rw [web_eq e f se, step, ← map_smul]
    congr 1
    funext i
    change (k+b) * _ + (_ + (z * x.H i - e.grain.width i)) = (k+b+z) * x.H i
    ring
  let S p := ∀ᶠ k in atTop, ∃ u, s.Seen (h.poster e (topAt d p k) u)
  have seen (p) : S p := by
    have mono : Monotone (fun p => ¬ S p) := by
      apply propagate
      intro r i z hz n a
      apply n
      filter_upwards [a,steps r i z hz,top_open e f se pos r] with k hp b u
      obtain ⟨v,m⟩ := hp
      exact ⟨u,g.echoes (b u v).1 m⟩
    obtain ⟨_,z,_,ge⟩ := sandwich e pos p
    by_contra no
    apply mono ge no
    filter_upwards [pure_tail z] with k hk
    obtain ⟨u,a⟩ := hk
    exact ⟨u,a.seen⟩
  have mono : Monotone (fun p => ∀ᶠ k in atTop, Warm s h e (topAt d p k)) := by
    apply propagate
    intro r i z hz n
    filter_upwards [n,steps r i z hz,seen (r + axis i z)] with k hk b high
    obtain ⟨u,p⟩ := hk
    obtain ⟨v,m⟩ := high
    exact ⟨v,g.enters m p (b u v).2⟩
  intro p
  obtain ⟨z,_,le,_⟩ := sandwich e pos p
  exact mono le (pure_tail z)

end

end Last

open Last

private theorem poster_eq {a b : Poster x w} (e : a.s = b.s) (h : a.q = b.q) :
    a = b := by
  cases a
  cases b
  cases e; cases h
  rfl

private theorem high_travel :
    Tendsto (fun p : Unit → ℚ => p ()) atTop atTop :=
  tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (fun _ => b)).mono (fun _ h => h ())

theorem high_surtitles {a : Road x Unit} {d : Road x (Option x.F)}
    (f : ∀ t, (d.f.obj t).val.tag.width = fan x t.level)
    (join : ∀ t, d.f.obj (bundle _ (fun j => j.elim (t.level ()) (fun _ => 0))) = a.f.obj t)
    (e : w.Seed) (se : x.F.supports e.grain.width) (pos : ∀ i, 0 < x.H i)
    (ha : a.Good) (h : d.Good)
    (g : s.Good) (pure : ∀ p : Poster x w, p.Pure → s.pure p)
    (steps : Steps s e h) :
    ∀ᶠ p in atTop, Warm s ha e (bundle _ p) := by
  filter_upwards [high_travel.eventually
    (propagation e f se pos h g pure steps 0)] with p hi
  have eq : d.f.obj (topAt d 0 (p ())) = a.f.obj (bundle _ p) := by
    rw [← join]
    unfold topAt
    rw [zero_add]
    congr 2
    funext j
    cases j <;> simp [Probe.Line.level, bundle]
  obtain ⟨u,k⟩ := hi
  have z : a.opened w e (bundle _ p) := by
    rw [Road.opened,Road.post,← eq]
    exact u
  have m : h.poster e _ u = ha.poster e _ z := poster_eq rfl eq
  exact ⟨z, m ▸ k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
