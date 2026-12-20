module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Lace
public import OAI.NumberTheory.RankCircuits.XL.Silk.OnRing

/-! # A vertical parameter and its reduction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}
variable {L : Type*} [Field L]
variable {G D : Span L} {ρ : F → L} {b : L} {W : Span F} {k : ℕ}

/-- Localization at the parameter. -/
abbrev tip (R : Span F) (t : F) : Span F := loc R (R * ⌜t⌝)
abbrev mistIdeal (R : Span F) (t : F) : Span F := tip R t * ⌜t⌝

structure Vertical (R : Span F) (t : F) (ρ : F → L) (G : Span L) : Prop where
  base : OnRing R ρ
  ne : t ≠ 0
  kernel : pull R ρ 0 = R * ⌜t⌝
  range : send ρ R = G
  chart : OnRing (tip R t) ρ
  noeth : Noeth R R
  sealed : Sealed G

lemma OnRing.vertical (a : OnRing R ρ) (nt : t ≠ 0)
    (ker : pull R ρ 0 = R * ⌜t⌝) (im : send ρ R = G) (nr : Noeth R R) (s : Sealed G) :
    ∃ q, Vertical R t q G ∧ ∀ x ∈ R, q x = ρ x := by
  have p := ker ▸ a.prime_ker
  obtain ⟨q,c,e⟩ := a.extend_den p.surround (fun x hx w =>
    hx.2 (ker ▸ a.mem_pull.mpr ⟨hx.1, Span.mem_zero.mpr w⟩))
  have b := a.congr e
  refine ⟨q,⟨b,nt,?_,?_,c,nr,s⟩,e⟩
  · rw [← ker]
    refine SetLike.ext fun x => ?_
    rw [a.mem_pull,b.mem_pull]
    exact and_congr_right fun hx => by rw [e x hx]
  · rw [← im]
    unfold send
    rw [Set.image_congr e]

namespace Vertical
variable (v : Vertical R t ρ G)
include v
local notation "V" => tip R t
local notation "μ" => mistIdeal R t

lemma box : Box R := v.base.box
lemma prime : PrimeAt R (R * ⌜t⌝) := v.kernel ▸ v.base.prime_ker
lemma t_mem : t ∈ R := by silk only [v.prime]
lemma le : R ≤ V := v.prime.le_loc
lemma point : Local V μ := by
  rw [show μ = V * (R * ⌜t⌝) by silk only [v.box,v.chart.box,v.le]]
  exact v.prime.local_loc

lemma inf : R ⊓ μ = R * ⌜t⌝ := by
  silk only [v.box,v.le,v.point,v.prime.loc_contract]

lemma noeth_G : Noeth G G := v.range ▸ v.base.noeth_send v.noeth

lemma map (hx : x ∈ R) : ρ x ∈ G := v.range ▸ mem_send ρ hx

lemma lift (hb : b ∈ G) : ∃ x ∈ R, ρ x = b :=
  (v.base.send_mem le_rfl).mp (v.range.symm ▸ hb)

lemma map_zero (hx : x ∈ R) : ρ x = 0 ↔ x ∈ R * ⌜t⌝ := by
  rw [← v.kernel,v.base.mem_pull,Span.mem_zero,and_iff_right hx]

lemma residue_zero (hx : x ∈ V) : ρ x = 0 ↔ x ∈ μ := by
  have p := v.chart.prime_ker
  have le := v.point.closed p.pocket p.proper
  have tk : t ∈ pull V ρ 0 := v.chart.mem_pull.mpr
    ⟨v.le v.t_mem, Span.mem_zero.mpr ((v.map_zero v.t_mem).mpr (by silk only [v.box]))⟩
  rw [show μ = pull V ρ 0 by silk only [p,le,tk], v.chart.mem_pull,
    Span.mem_zero, and_iff_right hx]

lemma residue_eq (hx : x ∈ V) (hy : y ∈ V) : ρ x = ρ y ↔ x-y ∈ μ := by
  rw [← sub_eq_zero,← v.chart.sub hx hy,v.residue_zero (sub_mem hx hy)]

lemma residue_frac (hx : x ∈ V) : ρ x ∈ frac G := by
  obtain ⟨z,hz,nzx,w⟩ := v.prime.mem_loc.mp hx
  refine v.sealed.box.mem_frac.mpr ⟨ρ z,v.map hz,mt (v.map_zero hz).mp nzx,?_⟩
  rw [← v.chart.mul (v.le hz) hx]
  exact v.map w

lemma unit (hx : x ∈ V) (g : ρ x ≠ 0) : UnitAt V x := by
  silk only [hx,v.point,mt (v.residue_zero hx).mpr g]

lemma regular (hx : x ∈ V) : ρ x ∈ G ↔ x ∈ R + μ :=
  (Iff.intro (v.lift (b := ρ x))
    (fun ⟨_,hy,e⟩ => e ▸ v.map hy)).trans
    ((exists_congr fun _ => and_congr_right fun hy =>
      eq_comm.trans (v.residue_eq hx (v.le hy))).trans Span.mem_add_iff.symm)

lemma peel (hx : x ∈ V) (g : x*t ∈ R) : x ∈ R := by
  silk only [hx,g,v.inf,v.ne,t⁻¹]

lemma peel_pow (hx : x ∈ V) (g : x * t ^ k ∈ R) : x ∈ R := by
  induction k generalizing x with
  | zero => simpa using g
  | succ k ih =>
    rw [pow_succ', ← mul_assoc] at g
    exact v.peel hx (ih (v.point.box.mul_mem hx (v.le v.t_mem)) g)

lemma peel_error (hk : 1 ≤ k) (hx : x ∈ V)
    (g : x*t ∈ R + μ ^ (k+1)) : x ∈ R + μ ^ k := by
  obtain ⟨y,hy,d⟩ := Span.mem_add_iff.mp g
  silk only [hk,hx,hy,d,v.point,v.inf,v.ne,t⁻¹]

lemma split (hx : x ∈ R) (nx : x ≠ 0) :
    ∃ y ∈ R, ρ y ≠ 0 ∧ ∃ k : ℕ, x = y * t ^ k := by
  classical
  have miss : ∃ k : ℕ, x ∉ R * ⌜t ^ k⌝ := by
    have lim := v.box.krull v.noeth v.prime.pocket v.prime.proper (FG.self R)
    by_contra! bad
    refine nx (Span.mem_zero.mp (lim ▸ Span.mem_iInf.mpr ?_))
    intro k
    silk only [bad k,v.box]
  generalize w : Nat.find miss = k
  have g : x ∉ R * ⌜t ^ k⌝ := w ▸ Nat.find_spec miss
  cases k with
  | zero => exact (g (by simpa)).elim
  | succ k =>
    have h : x ∈ R * ⌜t ^ k⌝ := not_not.mp (Nat.find_min miss (by omega))
    obtain ⟨y,hy,e⟩ := mem_mul_atom.mp h
    refine ⟨y,hy,mt (v.map_zero hy).mp ?_,k,e.symm⟩
    silk only [g,e]

lemma clear_t (hx : x ∈ frac R) : ∃ k : ℕ, x * t ^ k ∈ V := by
  obtain ⟨y,hy,ny,g⟩ := v.box.mem_frac.mp hx
  obtain ⟨z,hz,u,k,rfl⟩ := v.split hy ny
  exact ⟨k, by silk only [v.point,v.le,g,v.unit (v.le hz) u]⟩

lemma meet : adj R t⁻¹ ⊓ V = R := by
  refine le_antisymm (fun x hx => ?_) (le_inf (le_adj _ _) v.le)
  obtain ⟨g,w⟩ := Span.mem_inf.mp hx
  obtain ⟨k,h⟩ := (mem_adj_inv v.ne (by silk only [v.box,v.t_mem])).mp g
  rw [mul_comm] at h
  exact v.peel_pow w h

/-- Vanishing along a fiber to order k. -/
lemma inf_pow (hk : 1 ≤ k) : R ⊓ μ ^ k = R * ⌜t⌝ ^ k := by
  rw [mistIdeal,mul_pow,←atom_pow]
  rw [show V ^ k = V by silk only [v.point,hk]]
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_mul_atom.mp (Span.mem_inf.mp hx).2
    exact mem_mul_atom.mpr ⟨y,v.peel_pow hy (Span.mem_inf.mp hx).1,rfl⟩
  · silk only [v.box,v.le,v.t_mem]

lemma regular_test (hx : x ∈ V)
    (test : ∀ D, Bond G D → ∃ y ∈ R + μ, ρ y ∉ D ∧ x*y ∈ R + μ) :
    x ∈ R + μ := by
  refine (v.regular hx).mp (v.sealed.box.bond_test v.noeth_G ?_)
  intro D h
  obtain ⟨y,hy,g,m⟩ := test D h
  have yv : y ∈ V := by silk only [hy,v.le,v.point]
  refine ⟨ρ y,(v.regular yv).mpr hy,g,?_⟩
  rw [← v.chart.mul hx yv]
  exact (v.regular (v.chart.box.mul_mem hx yv)).mpr m

lemma thick_test (hk : 1 ≤ k) (hx : x ∈ V)
    (test : ∀ D, Bond G D → ∃ y ∈ R + μ ^ k, ρ y ∉ D ∧ x*y ∈ R + μ ^ k) :
    x ∈ R + μ ^ k := by
  induction k,hk using Nat.le_induction generalizing x with
  | base =>
    simp only [pow_one] at test ⊢
    exact v.regular_test hx test
  | succ k hk ih =>
    have u : μ ^ (k+1) ≤ μ := by silk only [v.point]
    have h := v.regular_test hx (fun D b =>
      let ⟨y,hy,g,m⟩ := test D b
      ⟨y,by silk only [hy,u],g,by silk only [m,u]⟩)
    obtain ⟨z,hz,d⟩ := Span.mem_add_iff.mp h
    obtain ⟨a,ha,e⟩ := mem_mul_atom.mp d
    have r := v.box
    have p := v.point
    have le := v.le
    have w : a ∈ R + μ ^ k := by
      refine ih ha (fun D b => ?_)
      obtain ⟨y,hy,g,m⟩ := test D b
      exact ⟨y,by silk (F := F),g,
        v.peel_error hk (by silk (F := F)) (by silk (F := F))⟩
    silk (F := F) [v.t_mem]

lemma high (h : FG R N) (le : N ≤ V) :
    ∃ k : ℕ, 1 ≤ k ∧ N ⊓ μ ^ k ≤ N * ⌜t⌝ := by
  have r := v.box
  have l := v.le
  have p := v.point
  obtain ⟨a,⟨ha,g⟩,w⟩ := h.clear v.prime.surround r.over le
  obtain ⟨k,e⟩ := r.artinRees v.noeth v.prime.pocket (FG.atom R a⁻¹) (h.over r)
  refine ⟨k+1,Nat.succ_pos _,?_⟩
  specialize e 1
  rw [mul_pow] at e
  silk (F := F) [v.inf_pow (Nat.succ_pos k),h.over r]

/-- Approximate simultaneous divisibility by a pair. -/
lemma match_pair (hx : x ∈ V) :
    ∃ k : ℕ, 1 ≤ k ∧
      (R + μ ^ k) / (1 + ⌜x⌝) ≤ R / (1 + ⌜x⌝) + μ := by
  have r := v.box
  have l := v.le
  have p := v.point
  obtain ⟨k,hk,w⟩ := v.high ((FG.self R).add (FG.atom R x)) (by silk (F := F))
  refine ⟨k,hk,fun y hy => ?_⟩
  obtain ⟨a,ha,_⟩ := Span.mem_add_iff.mp (show y ∈ R + μ ^ k by silk (F := F))
  obtain ⟨b,hb,_⟩ := Span.mem_add_iff.mp (show a*x ∈ R + μ ^ k by silk (F := F))
  have : a*x ∈ (R * ⌜t⌝) * ⌜x⌝ + R := by silk (F := F) [v.t_mem]
  obtain ⟨_,g,d⟩ := Span.mem_add_iff.mp this
  obtain ⟨c,hc,rfl⟩ := mem_mul_atom.mp g
  rw [← sub_mul] at d
  silk (F := F) [v.t_mem]

end Vertical

end OAI.NumberTheory.RankCircuits.XL.Silk
