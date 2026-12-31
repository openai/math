module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Orders

@[expose] public section
noncomputable section

/-! Soft uniqueness, for the purposes of the calibration statement.
As in comparison by images, but with dyadic subdivision.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Soft

open scoped NNReal
open Strand

variable {R S : Type} [CommRing R] [CommRing S]

structure Ray (R : Type) [CommRing R] where
  line : ℝ≥0 → Strand R
  anti : Antitone line
  prod (s t) : Product (line s) (line t) (line (s+t))
  soft (s) : Union (fun t : (Set.Ioi s)ᵒᵈ => line t.ofDual.val) (line s)
  scale (s n) : (line s) n = (line (Marks.size n * s)) 0
  ideals (s) : (line s).aug.range = (line s) 0

def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Law.ray {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {D : Sites.Display R} {M : Marks X D} (p : M.Law)
    {C} (c : M.Chart C) (T : D.Test) (a : Pattern X) : Ray T.base.unop where
  line s := p.strand T (s • a)
  anti _ _ h := p.strand_anti T (Pattern.smul_mono h le_rfl)
  prod s t := by rw [Pattern.add_smul]; exact (p.product c T ..).some
  soft := p.soft T a
  scale s n := by rw [p.strand0,p.strand_apply,← mul_smul]
  ideals _ := by rw [p.range,p.strand0]

namespace Ray

abbrev cut (r : Ray R) {s t : ℝ≥0} (h : s ≤ t) := incl (r.anti h)

theorem cut_comp (r : Ray R) {s t u : ℝ≥0} (h : s ≤ t) (k : t ≤ u) (v) :
    r.cut h (r.cut k v) = r.cut (h.trans k) v :=
  Over.comp _ _ _

theorem cut_right (r : Ray R) (u) {s t : ℝ≥0} (h : s ≤ t) (v w) :
    r.cut (add_le_add le_rfl h) ((r.prod u t).mul v w) =
    (r.prod u s).mul v (r.cut h w) := by
  simpa only [Over.id,cut,incl] using
    (r.prod u t).map (r.prod u s) (.refl _) (over (r.anti h))
      (over (r.anti (add_le_add le_rfl h))) v w

theorem flip (r : Ray R) (s) (v w) :
    (r.prod s s).mul v w = (r.prod s s).mul w v :=
  (Over.id _).symm.trans ((r.prod s s).comm _ le_rfl v w)

@[ext]
structure Hom (r : Ray R) (q : Ray S) (f : R →+* S) where
  map (s) : (r.line s).Mod →ₛₗ[f] (q.line s).Mod
  aug (s v) : (q.line s).aug (map s v) = f ((r.line s).aug v)
  comm {s t : ℝ≥0} (h : s ≤ t) (v) : map s (r.cut h v) = q.cut h (map t v)
  prod (s t) (v w) : map (s+t) ((r.prod s t).mul v w) = (q.prod s t).mul (map s v) (map t w)


variable {r : Ray R} {q : Ray S} {f : R →+* S} (a b : Hom r q f)

def canonical (h : ∀ s, Over (r.line s) (q.line s) f) : Hom r q f where
  map s := (h s).map
  aug s := (h s).aug
  prod _ _ := Product.map _ _ (h _) (h _) (h _)
  comm i v := by
    unfold cut incl
    rw [Over.comp,Over.comp]

private theorem gap (n : ℕ) (s t : ℝ≥0) (l : s ≤ t) (h : s + Marks.size n * t ≤ t) (v) :
    q.cut l (a.map t v) = q.cut l (b.map t v) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    obtain ⟨u,rfl⟩ : ∃ u, t = u+u := ⟨_,(add_halves t).symm⟩
    let m := q.prod u u
    have step (x y) : q.cut l (m.mul x (a.map u y)) = q.cut l (m.mul x (b.map u y)) := by
      rcases le_or_gt s u with k|k
      · have e (z) : q.cut (show u ≤ u+u by simp) (m.mul x z) =
            (q.line u).aug z • x := m.transition _ _ _
        rw [← q.cut_comp k (show u ≤ u+u by simp), ← q.cut_comp k (show u ≤ u+u by simp),
          e, e, a.aug, b.aug]
      · obtain ⟨d,rfl⟩ := exists_add_of_le k.le
        have du := le_of_add_le_add_left l
        cases n with
        | zero =>
          have := add_lt_add_of_lt_of_le k (le_refl (u + u))
          rw [Marks.size,pow_zero,inv_one,one_mul] at h
          exact (this.not_ge (h.trans (by simp))).elim
        | succ n =>
          rw [add_assoc, add_le_add_iff_left, mul_add,← add_mul, Marks.size_half] at h
          unfold m
          rw [q.cut_right u du, q.cut_right u du, ih n (Nat.lt_succ_self n) d u du h]
    obtain ⟨z,rfl⟩ := (r.prod u u).iso.surjective v
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add,map_add,map_add,map_add,map_add,i,j]
    | tmul v w =>
      change q.cut l (a.map _ ((r.prod u u).mul v w)) = _
      erw [a.prod,b.prod,step,q.flip _ (a.map u v),step,q.flip]


open Filter Topology

theorem unique : a = b := by
  ext s v
  obtain ⟨n,x,h,k,rfl⟩ := (eventually_pure v).exists
  obtain ⟨i,j⟩ := (r.soft s).union h
  let t := i.ofDual.val
  have l : s < t := i.ofDual.property
  have : Tendsto Marks.size atTop (𝓝 0) := by
    unfold Marks.size
    simpa only [← inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (show (1:ℝ≥0)<2 by norm_num))
  obtain ⟨m,p⟩ : ∃ m, s + Marks.size m * t ≤ t :=
    (((this.mul_const t).const_add s).eventually_mem
      (Iic_mem_nhds (by simpa using l))).exists
  have e : r.cut l.le ((r.line t).br j) = (r.line s).br h := Over.br _ _
  rw [map_smulₛₗ, map_smulₛₗ, ← e,a.comm,b.comm,gap a b m s t l.le p]

theorem exists_iff :
    Nonempty (Hom r q f) ↔ ∀ s, (r.line s) 0 ≤ Ideal.comap f ((q.line s) 0) := by
  constructor
  · rintro ⟨p⟩ s
    rw [← r.ideals,← q.ideals]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,p.aug s v⟩
  · intro h
    refine ⟨canonical fun s => ⟨fun {n x} hx => ?_⟩⟩
    rw [r.scale] at hx
    rw [q.scale]
    exact h _ hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Soft.Ray
