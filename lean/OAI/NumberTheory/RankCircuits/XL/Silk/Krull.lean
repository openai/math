module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Bridge
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Filtration

/-! # Nakayama, Artin–Rees and Krull intersection -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K L M N I J P Q m : Span F} {x y z : F}

lemma Box.nak (r : Box R) (p : Pocket R I) (f : FG R M) (n : Over R N)
    (h : M ≤ N + I * M) : ∃ x ∈ R, x - 1 ∈ I ∧ ⌜x⌝ * M ≤ N := by
  have om := f.over r
  have u : om.module r ≤ n.module r ⊔ p.ideal r • om.module r := by
    rw [← r.unpack_le, r.unpack_sup, r.unpack_smul, r.unpack_module, r.unpack_module]
    exact h
  obtain ⟨x,e,g⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    ((r.fg_module om).mpr f) le_rfl u
  refine ⟨x,x.prop,e,fun _ hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := mem_atom_mul.mp hx
  exact g (Submodule.smul_mem_pointwise_smul y x _ hy)

lemma Box.nak_zero (r : Box R) (p : Pocket R I) (proper : ¬1 ≤ I)
    (f : FG R M) (h : M ≤ I * M) : M = 0 := by
  obtain ⟨x,_,_,_⟩ := r.nak p f (show Over R 0 by silk) (by silk)
  silk [x⁻¹]

lemma Local.nak (l : Local R m) (f : FG R M) (n : Over R N) (h : M ≤ N + m * M) :
    M ≤ N := by
  obtain ⟨x,_,_,_⟩ := l.box.nak l.pocket f n h
  silk [x⁻¹]

lemma Local.nak_zero (l : Local R m) (f : FG R M) (h : M ≤ m * M) : M = 0 :=
  l.box.nak_zero l.pocket l.proper f h

lemma Box.artinRees (r : Box R) (h : Noeth R R) (p : Pocket R I)
    (f : FG R M) (n : Over R N) :
    ∃ k : ℕ, ∀ t : ℕ, I ^ (k+t) * M ⊓ N = I ^ t * (I ^ k * M ⊓ N) := by
  have om := f.over r
  have := r.noetherian_ring.mpr h
  have := (r.finite_module om).mpr f
  obtain ⟨k,e⟩ := Ideal.exists_pow_inf_eq_pow_smul (p.ideal r)
    ((n.module r).comap (om.module r).subtype)
  refine ⟨k,fun t => ?_⟩
  have g := congrArg (Submodule.map (om.module r).subtype) (e (k+t) (Nat.le_add_right ..))
  simp only [Nat.add_sub_cancel_left, ← Submodule.map_inf_eq_map_inf_comap,
    Submodule.map_smul'', Submodule.map_subtype_top] at g
  simpa only [r.unpack_inf, r.unpack_pow_smul, r.unpack_module] using congrArg r.unpack g

lemma Box.krull_mem (r : Box R) (h : Noeth R R) (p : Pocket R I)
    (f : FG R M) (n : Over R N) (a : ∀ t : ℕ, x ∈ N + I ^ t * M) :
    ∃ y ∈ R, y - 1 ∈ I ∧ y * x ∈ N := by
  have om := f.over r
  let L := R * ⌜x⌝
  obtain ⟨k,e⟩ := r.artinRees h p f (show Over R (N + L) by silk)
  obtain ⟨z,hz,d⟩ := Span.mem_add_iff.mp (a (k+1))
  specialize e 1
  have v : L ≤ N + I * L := by silk
  obtain ⟨y,hy,g,_⟩ := r.nak p (FG.atom R x) n v
  exact ⟨y,hy,g,by silk⟩

lemma Box.krull (r : Box R) (h : Noeth R R) (p : Pocket R I) (proper : ¬1 ≤ I)
    (f : FG R M) : (⨅ t : ℕ, I ^ t * M) = 0 := by
  refine le_bot_iff.mp (fun x hx => ?_)
  have a t := Span.mem_iInf.mp hx t
  obtain ⟨y,_,_,_⟩ := r.krull_mem h p f (show Over R 0 by silk)
    (x := x) (fun t => by silk [a t])
  silk

lemma Local.krull_mem (l : Local R m) (h : Noeth R R)
    (f : FG R M) (n : Over R N) (a : ∀ t : ℕ, x ∈ N + m ^ t * M) : x ∈ N := by
  obtain ⟨y,_,_,_⟩ := l.box.krull_mem h l.pocket f n a
  silk [y⁻¹]

lemma Local.krull (l : Local R m) (h : Noeth R R)
    (f : FG R M) (n : Over R N) : (⨅ t : ℕ, N + m ^ t * M) = N :=
  le_antisymm (fun _ g => l.krull_mem h f n (Span.mem_iInf.mp g))
    (le_iInf fun _ => le_sup_left)

/-- Uniform precision correction. -/
lemma Box.correct (r : Box R) (h : Noeth R R) (p : Pocket R I)
    (f : FG R L) (m : Over R M) (n : Over R N) :
    ∃ k : ℕ, ∀ t : ℕ, M ⊓ (N + I ^ (k+t) * L) ≤ (M ⊓ N) + I ^ t * M := by
  obtain ⟨k,e⟩ := r.artinRees h p f (show Over R (M + N) by silk)
  refine ⟨k, fun t x hx => ?_⟩
  obtain ⟨a,ha,d⟩ := Span.mem_add_iff.mp (Span.mem_inf.mp hx).2
  have : x - a ∈ I ^ t * M + I ^ t * N := by silk [e t]
  obtain ⟨b,hb,_⟩ := Span.mem_add_iff.mp this
  silk [sub_right_comm x a b]

end OAI.NumberTheory.RankCircuits.XL.Silk
