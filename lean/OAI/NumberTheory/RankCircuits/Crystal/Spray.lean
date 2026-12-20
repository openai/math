module
public import OAI.NumberTheory.RankCircuits.Crystal.Current
public import OAI.NumberTheory.RankCircuits.Crystal.Stars
public import OAI.NumberTheory.RankCircuits.Crystal.Algebra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Multiset
local notation "G" => Grid J.d

abbrev sparse (a : r.page.Pole) (n : ℕ) : Series r.p G ℕ := (center a).soft n

abbrev spray (a : r.page.Pole) (g : G) (n : ℕ) : Series r.p G ℕ :=
  (linear {a,a.shift g}).soft n

variable {r} {a : r.page.Pole} {g : Grid J.d} {d n : ℕ} {f : Grid J.d → ℂ}

lemma sparse_iff :
    (r.sparse a n).At d f ↔ Approx n (replicate d a) f := .rfl

lemma shift_one : shift (replicate d a) g = replicate d (a.shift g) := by
  simp [shift]

lemma spray_iff :
    (r.spray a g n).At d f ↔
    Approx n (replicate d a + replicate d (a.shift g)) f := by
  rw [spray,linear_at, show ({a,a.shift g}:r.page.Basket) = {a}+{a.shift g} by simp,smul_add]
  simp [nsmul_singleton]

lemma spray_left (h : (r.sparse a n).At d f) :
    (r.spray a g n).At d f :=
  spray_iff.mpr ((sparse_iff.mp h).inflate le_self_add)

lemma spray_right (h : (r.sparse a n).At d f) (hd : d < J.d ^ 2) :
    (r.spray a g n).At d (fun t => f (t+g)) :=
  spray_iff.mpr (((sparse_iff.mp h).turn (by simpa) g).inflate
    (by rw [shift_one]; exact le_add_self))

lemma sparse_fr (h : (r.sparse a n).At d f) : (r.soft n).Fr (d+2) f :=
  (sparse_iff.mp h).crystal (by simp)

/-- Sparse differences integrate with loss ε. -/
theorem collect (a : r.page.Pole) (pos : 0 < d) (lim : 4*d < J.d ^ 2)
    (bd : ∀ t, r.p.B 0 (f t))
    (delta : ∀ g : G, g ≠ 0 → (r.spray a g n).At d (fun t => f (t+g)-f t)) :
    (r.soft n).Fr (d+6) (fun t => r.s * f t) := by
  have ha : a ∈ replicate d a := by exact mem_replicate.mpr ⟨pos.ne',rfl⟩
  refine (primitive_pair (n:=n) (r.p.teq.mpr r.unitM) ha
    (by simpa) ?_ bd ?_).elim ?_
  · intro g hg
    rw [shift_one]
    refine disjoint_left.mpr fun hx hy => hg (Subtype.ext ?_)
    have h := congrArg Pole.val ((mem_replicate.mp hy).2.symm.trans (mem_replicate.mp hx).2)
    simpa using h
  · intro g
    rw [shift_one]
    rcases eq_or_ne g 0 with rfl|hne
    · rw [diff_zero]; exact mild_zero.approx
    · exact spray_iff.mp (delta g hne)
  · rintro c ⟨hc,h⟩
    have k := (sparse_fr (sparse_iff.mpr h)).smul (r.page.p.ts.down.mono (by decide))
    exact (k.add ((bead_fr a r.pin).soft.smul hc)).congr fun t => by
      change _ = r.s * (f t - c*r.page.η a t) + c * (r.s*r.page.η a t)
      ring

lemma spray_div {i : ℕ} (h : (r.spray a g (n+i)).At d f)
    (bd : ∀ t, r.p.B i (f t)) :
    (r.spray a g n).At d (fun t => f t / r.s^i) := by
  simp only [div_eq_mul_inv, mul_comm _ (r.s^i)⁻¹]
  refine spray_iff.mpr ((spray_iff.mp h).scale (r.p.ts.pow i).inv.down (by omega) ?_)
  exact fun t => ((r.p.ts.pow i).inv.down.mul (bd t)).mono (by omega)

/-- Integrate tiny sparse differences with no ε loss on the function. -/
theorem collect_small (a : r.page.Pole) (pos : 0 < d) (lim : 4*d < J.d ^ 2)
    (bd : ∀ t, r.p.B 1 (f t))
    (delta : ∀ g : G, g ≠ 0 → (r.spray a g (n+1)).At d (fun t => f (t+g)-f t)) :
    (r.soft n).Fr (d+6) f := by
  have hs : r.s ≠ 0 := r.p.ts.ne
  have h (t) : r.p.B 0 (f t / r.s) := (bd t).div r.p.ts
  simpa [← mul_div_assoc, hs] using collect (n:=n) a pos lim (f:=fun t => f t / r.s) h
    (fun g hg => by
      simpa [sub_div] using spray_div (delta g hg) (fun _ => (bd _).sub (bd _)))

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
