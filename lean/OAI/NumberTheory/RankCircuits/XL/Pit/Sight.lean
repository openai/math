module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip
public import OAI.NumberTheory.RankCircuits.XL.Gal.Tap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

abbrev 𝔯 (p : Nat.Primes) := PadicInt.toZMod (p := p)
abbrev 𝔭 (p : Nat.Primes) : ℤ_[p] := (p : ℕ)

lemma red_p (p : Nat.Primes) : 𝔯 p (𝔭 p) = 0 := by rw [𝔭,map_natCast,ZMod.natCast_self]

lemma red_dvd {x : ℤ_[p]} (h : 𝔯 p x = 0) : 𝔭 p ∣ x :=
  (PadicInt.norm_lt_one_iff_dvd _).mp (padic_zero_iff.mp h)

variable {R : Type} [AddCommGroup R] [Module ℤ_[p] R]

/-- Cauchy difference with twisting scalar. -/
def diff (r : G p → ℤ_[p]) (y : G p → R) (g h) :=
  y (g*h) - y g - r g • y h

lemma diff_sub (r : G p → ℤ_[p]) (x y : G p → R) (g h) :
    diff r (x-y) g h = diff r x g h - diff r y g h := by
  simp only [diff,Pi.sub_apply,smul_sub]; abel

lemma diff_add (r : G p → ℤ_[p]) (x y : G p → R) (g h) :
    diff r (x+y) g h = diff r x g h + diff r y g h := by
  simp only [diff,Pi.add_apply,smul_add]; abel

lemma diff_one (y : G p → R) (g h) :
    diff 1 y g h = y (g*h) - y g - y h := by simp [diff]

variable [TopologicalSpace R]

/-- Additive quotient detector; total function, used only on S. -/
structure Sight (S T : Submodule ℤ_[p] R) where
  see : R → F p
  cont : ContinuousOn see S
  add {x y} : x ∈ S → y ∈ S → see (x+y) = see x + see y
  scale (c : ℤ_[p]) {x} : x ∈ S → see (c • x) = 𝔯 p c * see x
  kills {x} : x ∈ S → x ∈ T → see x = 0

namespace Sight

variable {S T : Submodule ℤ_[p] R} (s : Sight S T)

lemma zero : s.see 0 = 0 := s.kills S.zero_mem T.zero_mem

lemma sub {x y} (hx : x ∈ S) (hy : y ∈ S) : s.see (x-y) = s.see x - s.see y := by
  rw [eq_sub_iff_add_eq, ← s.add (S.sub_mem hx hy) hy, sub_add_cancel]

lemma eq {x y} (hx : x ∈ S) (hy : y ∈ S) (h : x-y ∈ T) : s.see x = s.see y := by
  rw [← sub_eq_zero, ← s.sub hx hy]
  exact s.kills (S.sub_mem hx hy) h

lemma bend (r : G p → ℤ_[p]) {y : G p → R} (hy : ∀ g, y g ∈ S) (g h) :
    s.see (diff r y g h) =
      s.see (y (g*h)) - s.see (y g) - 𝔯 p (r g) * s.see (y h) := by
  rw [diff,s.sub (sub_mem (hy _) (hy _)) (S.smul_mem _ (hy _)),s.sub (hy _) (hy _),
    s.scale _ (hy _)]

lemma tip (σ : G p →* F p) (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    (y : G p → R) (cy : Continuous y) (hy : ∀ g, y g ∈ S)
    (law : ∀ g h, diff r y g h ∈ T)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ T) :
    Tip σ (s.see ∘ y) where
  cont := s.cont.comp_continuous cy hy
  law g h := by
    have e := s.kills (x := diff r y g h)
      (sub_mem (sub_mem (hy _) (hy _)) (S.smul_mem _ (hy _))) (law g h)
    rw [s.bend _ hy,hr,sub_sub,sub_eq_zero] at e
    exact e
  pinned h := s.kills (hy _) (pinned h)

omit [TopologicalSpace R] in
private lemma linear (f : S →+ F p) (c : ℤ_[p]) (x : S) :
    f (c • x) = 𝔯 p c * f x := by
  let n := (𝔯 p c).val
  have e : (n : F p) = 𝔯 p c := ZMod.natCast_zmod_val _
  obtain ⟨b,hb⟩ := red_dvd (x := c - (n : ℤ_[p])) (by rw [map_sub,map_natCast,e,sub_self])
  rw [← e, sub_eq_iff_eq_add.mp hb, add_smul, map_add, Nat.cast_smul_eq_nsmul, map_nsmul,
    nsmul_eq_mul, mul_smul, 𝔭, Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self,zero_mul,zero_add]

variable [T2Space R] [IsTopologicalAddGroup R] [ContinuousSMul ℤ_[p] R]

private lemma continuous (fg : S.FG) (f : S →+ F p) : Continuous f := by
  have : Module.Finite ℤ_[p] S := Module.Finite.iff_fg.mpr fg
  let K : Submodule ℤ_[p] S :=
    { f.ker with
      smul_mem' := fun c _ (h : _ = 0) => show _ = 0 by rw [linear,h,mul_zero] }
  have closed := (Submodule.isCompact_of_fg (IsNoetherian.noetherian K)).isClosed
  rw [continuous_iff_isClosed]
  intro V _
  let J := V ∩ Set.range f
  choose y hy using fun a : J => a.property.2
  have e : f ⁻¹' V = ⋃ a, (fun x => x - y a) ⁻¹' (K : Set S) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      exact ⟨⟨f x,hx,x,rfl⟩,show _ = 0 by rw [map_sub,hy,sub_eq_zero]⟩
    · rintro ⟨a,(ha : _ = 0)⟩
      rw [map_sub,hy,sub_eq_zero] at ha
      exact show f x ∈ V from ha.symm ▸ a.property.1
  rw [e]
  exact isClosed_iUnion_of_finite fun a => closed.preimage (continuous_id.sub continuous_const)

lemma detect (fg : S.FG) (span : ∀ x ∈ S, 𝔭 p • x ∈ T)
    {x} (hx : x ∈ S) (h : ∀ s : Sight S T, s.see x = 0) : x ∈ T := by
  classical
  by_contra n
  obtain ⟨f,fx,ft⟩ := Tap.detect (p := p) (x := (⟨x,hx⟩ : S))
    (T.comap S.subtype).toAddSubgroup
    (fun y => show (p : ℕ) • y.val ∈ T by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
      exact span _ y.property)
    n
  let g (y : R) := if h : y ∈ S then f ⟨y,h⟩ else 0
  have eq (y : R) (hy : y ∈ S) : g y = f ⟨y,hy⟩ := dite_eq_left hy
  let s : Sight S T :=
    { see := g
      cont := continuousOn_iff_continuous_domRestrict.mpr
        ((continuous fg f).congr fun y => (eq _ y.property).symm)
      add := fun ha hb => by
        rw [eq _ (add_mem ha hb),eq _ ha,eq _ hb]
        exact map_add f ⟨_,ha⟩ ⟨_,hb⟩
      scale := fun c _ ha => by
        rw [eq _ (S.smul_mem _ ha),eq _ ha]
        exact linear f c ⟨_,ha⟩
      kills := fun ha ht => (eq _ ha).trans (ft _ ht) }
  exact fx ((eq x hx).symm.trans (h s))

/-- Vanishing at probes suffices to upgrade approximate cocycles. -/
lemma pass (S T : Submodule ℤ_[p] R) (fg : S.FG) (span : ∀ x ∈ S, 𝔭 p • x ∈ T)
    {σ : G p →* F p} {q} (probe : Probes σ q)
    (r : G p → ℤ_[p]) (hr : ∀ g, 𝔯 p (r g) = σ g)
    (y : G p → R) (cy : Continuous y) (hy : ∀ g, y g ∈ S)
    (pinned : σ (tau p) ≠ 1 → y (tau p) ∈ T)
    (hit : ∀ i, y (q i) ∈ T)
    (law : ∀ g h, diff r y g h ∈ T) :
    ∀ g, y g ∈ T := fun g =>
  detect fg span (hy g) fun s =>
    congrFun (probe _ (s.tip σ r hr y cy hy law pinned)
      (fun i => s.kills (hy _) (hit i))) g

end Sight
end OAI.NumberTheory.RankCircuits.XL.Pit
