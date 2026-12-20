module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Fabric

/-!
# Smooth branches

If the maximal ideal of the point ring becomes principal on a component,
the corresponding quotient has uniserial ideals. This simple fact
constrains the incidence geometry, and also ensures the *edge* ring
(composition of valuation rings) is root-closed.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {R m I : Span F} {a b : F}

def Slender (R m I : Span F) : Prop :=
  ∃ y ∈ m, m ≤ I + R * ⌜y⌝

lemma Slender.grade (h : Slender R m I) (r : Local R m) (sh : Shut R m)
    (i : Pocket R I) (ha : a ∈ R) (hn : a ∉ I) :
    ∃ n : ℕ, I + R * ⌜a⌝ = I + R * m ^ n := by
  classical
  have e : ∃ n : ℕ, a ∉ I + R * m ^ n :=
    not_forall.mp fun k => hn (sh i k)
  have z : a ∈ I + R * m ^ 0 := by silk
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find e ≠ 0 from fun hz =>
    Nat.find_spec e (by rwa [hz]))
  have next : a ∉ I + R * m ^ (n+1) := by simpa [eq] using Nat.find_spec e
  have now : a ∈ I + R * m ^ n := not_not.mp <| Nat.find_min e (by omega)
  obtain ⟨y,hy,h⟩ := h
  have pow (k : ℕ) : R * m ^ k ≤ I + R * ⌜y ^ k⌝ := by
    induction k with
    | zero => silk
    | succ k ih => silk
  have : a ∈ I + R * ⌜y ^ n⌝ := by silk [pow n]
  obtain ⟨b,hb,_,hc,e⟩ := Span.mem_add.mp this
  obtain ⟨c,hc,rfl⟩ := mem_mul_atom.mp hc
  exact ⟨n, by silk [pow n,c⁻¹]⟩

lemma Slender.total (h : Slender R m I) (r : Local R m) (sh : Shut R m)
    (i : Pocket R I) (ha : a ∈ R) (hb : b ∈ R) :
    a ∈ I + R * ⌜b⌝ ∨ b ∈ I + R * ⌜a⌝ := by
  by_cases xa : a ∈ I; · silk
  by_cases xb : b ∈ I; · silk
  obtain ⟨n,en⟩ := h.grade r sh i ha xa
  obtain ⟨k,ek⟩ := h.grade r sh i hb xb
  rcases le_total n k with t|t
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le t; silk
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le t; silk


lemma edge_local {W M : Span F} (r : Local R m) (w : Local W M) (le : R ≤ W) :
    Local (R+M) (m+M) where
  box := by silk
  pocket := by silk
  proper h := by
    obtain ⟨a,ha,b,hb,e⟩ := Span.mem_add.mp (Span.one_le.mp h)
    silk [(1-a)⁻¹, (show 1-a = b by rw [← e,add_sub_cancel_left])]
  inv a ha hn := by
    obtain ⟨b,hb,c,hc,e⟩ := Span.mem_add.mp ha
    have na : a ≠ 0 := by silk
    have nb : b ≠ 0 := by silk
    have := inv_sub_inv na nb
    silk

namespace Fabric

variable {P V : Type*}
variable (T : Fabric F P V)

/-- Approximate at all components simultaneously from a point, after
allowing a denominator unit at all components. -/
lemma fraction (x : P) {a : V → F} (ha : ∀ v, a v ∈ T.W v) :
    ∃ b ∈ T.R x, ∃ c ∈ T.R x, ∀ v, UnitAt (T.W v) c ∧
      b - c * a v ∈ T.W v * ⌜T.z⌝ := by
  obtain ⟨f,h⟩ := T.weak a ha
  obtain ⟨d,D,hD,u,k⟩ := T.clear (a := f) (fun v => by silk [T.vertical v,h v,ha v])
  refine ⟨_,(T.mem.mp k).2 x,_,(T.mem.mp hD).2 x,fun v => ?_⟩
  rw [mul_right_comm D f, ← mul_sub]
  silk [T.vertical v,u v,h v,T.tw x d v]

private lemma sep (x : P) {v w : V} (n : v ≠ w) :
    ∃ a ∈ T.R x, UnitAt (T.W v) a ∧ a ∈ T.W w * ⌜T.z⌝ := by
  classical
  obtain ⟨a,ha,c,_,h⟩ := T.fraction x (a := fun u => if v = u then 1 else 0)
    (fun u => by split <;> silk [T.vertical u])
  have hv := h v; rw [ite_eq_left rfl,mul_one] at hv
  have hw := h w; rw [ite_eq_right n,mul_zero,sub_zero] at hw
  exact ⟨a,ha,by silk [T.vertical v],hw.2⟩

lemma unique {x : P} {v w : V} (iv : T.R x ≤ T.W v) (iw : T.R x ≤ T.W w)
    (i : Pocket (T.R x) I) (h : Slender (T.R x) (T.m x) I)
    (hv : I ≤ T.W v * ⌜T.z⌝) (hw : I ≤ T.W w * ⌜T.z⌝) : v = w := by
  apply of_not_not
  intro n
  obtain ⟨a,ha,ua,ma⟩ := T.sep x n
  obtain ⟨b,hb,ub,mb⟩ := T.sep x (Ne.symm n)
  rcases h.total (T.point x) (T.shut x) i ha hb with k|k
  · silk [T.vertical v]
  · silk [T.vertical w]

def Smooth : Prop :=
  ∀ x v, T.R x ≤ T.W v →
    Slender (T.R x) (T.m x) (T.R x ⊓ (T.W v * ⌜T.z⌝))

lemma edge_root (sm : T.Smooth) {x v} (inc : T.R x ≤ T.W v) :
    RootClosed T.K (T.R x + T.W v * ⌜T.z⌝) := by
  classical
  intro a ha n hn h
  have site := T.site x
  have w := T.vertical v
  have wa := T.wroot v ha hn (by silk)
  obtain ⟨b,hb,c,hc,k⟩ := T.fraction x (a := fun u => if v = u then a else 0)
    (fun u => by split <;> simp_all only [zero_mem])
  obtain ⟨uc,e⟩ := k v
  rw [ite_eq_left rfl] at e
  let R := T.R x
  let M := T.W v * ⌜T.z⌝
  rcases (sm x v inc).total (T.point x) (T.shut x) (by silk) hb hc with d|d
  · have : a - b/c ∈ M := by
      rw [sub_div' uc.ne, mul_comm a]
      silk
    silk
  · have : c ∈ M + R * ⌜a*c⌝ := by silk
    obtain ⟨z,hz,_,hp,e⟩ := Span.mem_add.mp this
    obtain ⟨p,hp,rfl⟩ := mem_mul_atom.mp hp
    have pc : (1-p*a)*c ∈ M := by
      rw [sub_mul,one_mul,mul_assoc]
      silk
    have pu : UnitAt (R+M) (p*a) := by silk [edge_local (T.point x) w inc]
    silk [mul_pow p a n,p⁻¹,edge_local (T.point x) w inc]

end Fabric
end OAI.NumberTheory.RankCircuits.XL.Fiber
