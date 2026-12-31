module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsClosure

/-!
# Attainment supplement to the orbit theorem

The slope formula bound is sharp (already in orbit theorem).
Here remove the possible ambiguity: the sharp isocrystal does occur from a framed chain,
so over a geometric base some neutral word attains effective orbit dimension n.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits

variable {p n : ℕ} [Fact p.Prime] {E : Type} {k : Type} [Field k]

/-- Reachable even along rank-one steps. -/
private def linked (x y : Lats p n E k) : Prop :=
  ∃ (w : List (Step n E)) (c : Chain p w k),
    c.src = x ∧ c.tgt = y ∧ ∀ s ∈ w, s.rank = 1

private theorem linked.nil (x : Lats p n E k) : linked x x :=
  ⟨[], .nil _ _, rfl, rfl, by simp⟩

private theorem linked.trans {x y z : Lats p n E k} :
    linked x y → linked y z → linked x z := by
  rintro ⟨w, c, h₁, h₂, h₃⟩ ⟨v, d, h₄, h₅, h₆⟩
  refine ⟨w ++ v, c.append d (h₂.trans h₄.symm), h₁, h₅, fun s hs => ?_⟩
  exact (List.mem_append.mp hs).elim (h₃ s) (h₆ s)

private theorem linked.rev {x y : Lats p n E k} :
    linked x y → linked y x := by
  rintro ⟨w, c, h₁, h₂, h₃⟩
  refine ⟨_, c.rev Step.rev (fun _ _ _ => Step.Rel.rev), h₂, h₁, ?_⟩
  simpa using h₃

open Function

private theorem linked.step [DecidableEq E] (hn : 1 ≤ n) (x : Lats p n E k) (i : E)
    {u v : Lat p n k} (h : Lat.Down 1 u v) :
    linked (update x i u) (update x i v) := by
  let s : Step n E := ⟨i, true, 1, Nat.one_pos, hn⟩
  have g : Lats.Edge s (update x i u) (update x i v) := by
    constructor
    · simpa [s]
    · intro j hj; change j ≠ i at hj; simp [hj]
  exact ⟨[s], .single _ _ _ g, rfl, rfl, by simp [s]⟩

variable [CharP k p] [IsAlgClosed k]

private theorem linked.one [DecidableEq E] (hn : 1 ≤ n) (x : Lats p n E k) (i : E)
    (u v : Lat p n k) :
    linked (update x i u) (update x i v) := by
  have go {b a : Lat p n k} (hab : a ≤ b) : linked (update x i b) (update x i a) :=
    Lat.down_induction (fun a b => linked (update x i b) (update x i a))
      (fun _ => linked.nil _)
      (fun _ hd ih => (linked.step hn x i hd).trans ih) hab
  exact (go (inf_le_left (b := v))).trans (go inf_le_right).rev

private theorem linked.all [Finite E] (hn : 1 ≤ n) (x y : Lats p n E k) :
    linked x y := by
  classical
  let := Fintype.ofFinite E
  suffices ∀ (s : Finset E) (z : Lats p n E k), (∀ i ∉ s, z i = y i) → linked z y from
    this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro z h
    have : z = y := funext fun i => h i (by simp)
    rw [this]; exact linked.nil _
  | insert i s _ ih =>
    intro z h
    have h1 := linked.one hn z i (z i) (y i)
    rw [update_eq_self] at h1
    refine h1.trans (ih _ fun j hj => ?_)
    obtain rfl | hj' := eq_or_ne j i
    · simp
    · simpa [hj'] using h j (by simp [hj', hj])

open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas

variable (p n) [Fintype E] [Nonempty E] (σ : Equiv.Perm E)

/-- Effective dimension bound is attained by a chain, for some neutral word. -/
theorem dimension_attained (hn : 2 ≤ n) :
    ∃ w : List (Step n E), Neutral σ w ∧ (∀ s ∈ w, s.rank = 1) ∧
      ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
        ∃ x : (std p k σ w l).BasePts,
          ratPt x ∉ basicStd p k σ w l ∧
          ∀ (u : ℕ) (hr : Room w l u) (pos : 0 < (u : ℕ∞)),
            dimSet ((actStd _ _ _ _ hr pos).orbitSet x) =
              ↑(jetDim n E l) + n := by
  obtain ⟨C, q, hq, bal, hne, hgap⟩ :=
    (orbit_theorem p σ ([] : List (Step n E))).sharp k hn
  let b := C⁻¹
  have hb : HasSlopes σ b⁻¹ q := by simpa [b]
  let R := CommAlgCat.of k k
  let L := Lats.std p n E k
  obtain ⟨w, c, hsrc, htgt, rank⟩ := linked.all (by omega) L (L.gauge (inGhost b))

  -- Attach the frame of basis b at any level.
  have lifts (l : ℕ) (h : 0 < l) :
      ∃ x : (std p k σ w l).BasePts, Represents x b := by
    let d : Chain p w R := c
    have src : d.pt.src = latSpace.std p n E R := by
      have : d.src = Lats.std p n E R := hsrc
      rw [Chain.pt_src, this, Lats.pt_std]
    let y : paths p k w R := ⟨(d.pt, ()), src⟩
    have tgt : y.val.1.tgt = ((Lats.std p n E R).gauge (inGhost b)).pt :=
      congrArg (Lats.pt (A := R)) htgt
    have moduli := (((preparation p k σ w).frames l h).columns R).moduli y b tgt
    obtain ⟨x, -, hx⟩ := moduli.exists
    exact ⟨x, hx⟩

  -- Not basic since slope lists unique up to permutation.
  have not_basic : ¬ Basic σ b⁻¹ := by
    intro h
    apply hne
    funext e i
    obtain ⟨π, hπ⟩ := ((orbit_theorem p σ w).classification b⁻¹).unique hb h e
    exact hπ i

  obtain ⟨l₀, D, onset⟩ := (orbit_theorem p σ w).uniform
  refine ⟨w, ?_, rank, l₀, fun l hl => ?_⟩
  · have crys := (onset l₀ le_rfl k).1
    obtain ⟨_, hx⟩ := lifts l₀ crys.pos
    exact (crys.neutral hx hb).mp bal
  · obtain ⟨crys, -, orbits⟩ := onset l hl k
    obtain ⟨x, hx⟩ := lifts l crys.pos
    refine ⟨x, fun h => not_basic ((crys.basic hx).mpr h), fun u hr pos => ?_⟩
    obtain ⟨m, hm, hd⟩ := (orbits u hr pos x).dimension hx hb
    have : m = n := by exact_mod_cast (hm.symm.trans hgap)
    rwa [this] at hd

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
