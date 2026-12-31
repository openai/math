module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Apart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Sparse descent of actions

We apply this over a localization of a column ring $B$:
the unit comparisons invariant concerns all $x,y$ originally acting by units.
Kernel splits preserve these units along the compressed actions.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P} {F : W.Frame d} {s : Scores A d.R}
  {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

structure Roam (F : W.Frame d) (s : Scores A d.R) (a b : B →ₐ[k] d.R) : Prop where
  rat x : s.rat (b x)
  fresh : ∃ J : Set P.I, J.Countable ∧
    ∀ (I : Finset P.I), Disjoint ↑I J → ∀ x, a x ∈ d.onWord I → b x = a x
  weighs : ∃ c : ℝ, 0 < c ∧ ∀ x, c * s.rank (b x) ≤ s.rank (a x)
  apart (x y : Bˣ) : F.Apart s (Units.map a x) (Units.map a y) →
    F.Apart s (Units.map b x) (Units.map b y)

variable {a b c : B →ₐ[k] d.R}


theorem Roam.refl (hr : ∀ x, s.rat (a x)) : F.Roam s a a :=
  ⟨hr, ⟨∅, Set.countable_empty, fun _ _ _ _ => rfl⟩,
    ⟨1, one_pos, fun _ => le_of_eq (one_mul _)⟩, fun _ _ h => h⟩

theorem Roam.trans (h : F.Roam s a b) (i : F.Roam s b c) : F.Roam s a c := by
  refine ⟨i.rat, ?_, ?_, fun x y ha => i.apart x y (h.apart x y ha)⟩
  · obtain ⟨J, hJ, h⟩ := h.fresh
    obtain ⟨K, hK, i⟩ := i.fresh
    refine ⟨J ∪ K, hJ.union hK, fun I d x hx => ?_⟩
    have e := h I (d.mono_right Set.subset_union_left) x hx
    exact (i I (d.mono_right Set.subset_union_right) x (e.symm ▸ hx)).trans e
  obtain ⟨j,hj,h⟩ := h.weighs
  obtain ⟨k,hk,i⟩ := i.weighs
  exact ⟨j*k, mul_pos hj hk, fun x => (mul_assoc ..).le.trans <|
    (mul_le_mul_of_nonneg_left (i x) hj.le).trans (h x)⟩

theorem Roam.comp (h : F.Roam s a b) (f : C →ₐ[k] B) :
    F.Roam s (a.comp f) (b.comp f) :=
  ⟨fun _ => h.rat _, h.fresh.imp fun _ => And.imp_right fun e I d _ => e I d _,
    h.weighs.imp fun _ => And.imp_right fun e _ => e _,
    fun x y => h.apart (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom y)⟩


variable [s.Play d]

theorem Roam.zero (h : F.Roam s a b) {x} (hx : a x = 0) : b x = 0 := by
  obtain ⟨j,hj,h⟩ := h.weighs
  by_contra hn
  have e : 0 < s.rank (b x) := lt_of_le_of_ne' (s.rank_nonneg _) (s.rank_eq_zero.not.mpr hn)
  exact (mul_pos hj e).not_ge <| (h x).trans_eq (s.rank_eq_zero.mpr hx)

variable [W.Laws] (hF : F.Good s) (split : W.KerSplit) (hs : F.Splittable s)

include hF split hs

theorem exists_roam (hr : ∀ x, s.rat (a x)) (x : B) :
    ∃ b c : B →ₐ[k] d.R, F.Forks s a x b c ∧ F.Roam s a b ∧ F.Roam s a c := by
  rcases (s.rank_nonneg (a x)).eq_or_lt with h|h
  · exact ⟨_,_,.inr ⟨.inl h.symm,rfl,rfl⟩, .refl hr, .refl hr⟩
  rcases (s.rank_le_one (a x)).eq_or_lt with i|i
  · exact ⟨_,_,.inr ⟨.inr i,rfl,rfl⟩, .refl hr, .refl hr⟩
  obtain ⟨b,c,e⟩ := hs a x (hr x) h i
  have hf : F.Forks s a x b c := .inl e
  obtain ⟨J,hJ,hp⟩ := e.sparse
  have p := sub_pos.mpr i
  exact ⟨b,c,hf,
    ⟨fun y => (hf.rat hF (hr y)).1, ⟨J,hJ,fun u v y hy => (hp u v y hy).1⟩,
     ⟨_,p,fun y => le_trans (le_add_of_nonneg_right (mul_nonneg h.le (s.rank_nonneg _)))
       (hf.rank_le hF split (hr y))⟩, fun _ _ g => ((F.apartRelation s).split hr e g).1⟩,
    ⟨fun y => (hf.rat hF (hr y)).2, ⟨J,hJ,fun u v y hy => (hp u v y hy).2⟩,
     ⟨_,h,fun y => le_trans (le_add_of_nonneg_left (mul_nonneg p.le (s.rank_nonneg _)))
       (hf.rank_le hF split (hr y))⟩, fun _ _ g => ((F.apartRelation s).split hr e g).2⟩⟩

-- prime via Ideal of refinably killable elements

theorem exists_roam_prime (hr : ∀ x, s.rat (a x)) :
    ∃ p : Ideal B, p.IsPrime ∧
      ∀ x ∉ p, ∃ b, F.Roam s a b ∧ IsUnit (b x) := by
  let I : Ideal B := {
    carrier := {x | ∀ b, F.Roam s a b → ∃ c, F.Roam s b c ∧ c x = 0}
    zero_mem' := fun b h => ⟨b, .refl h.rat, map_zero _⟩
    add_mem' := by
      intro x y hx hy b h
      obtain ⟨c,i,j⟩ := hx b h
      obtain ⟨d,m,n⟩ := hy c (h.trans i)
      exact ⟨d, i.trans m, by rw [map_add,m.zero j,n,add_zero]⟩
    smul_mem' := by
      intro x y hy b h
      obtain ⟨c,i,j⟩ := hy b h
      exact ⟨c,i, by rw [smul_eq_mul,map_mul,j,mul_zero]⟩ }
  have hn : I ≠ ⊤ := by
    let := s.nontrivial
    intro h
    have m : 1 ∈ I := h.symm ▸ Submodule.mem_top
    obtain ⟨_,_,w⟩ := m a (.refl hr)
    rw [map_one] at w
    exact one_ne_zero w
  obtain ⟨p,hp,l⟩ := Ideal.exists_le_maximal I hn
  refine ⟨p,hp.isPrime,fun x hx => ?_⟩
  by_contra! fail
  apply hx
  apply l
  intro b hb
  obtain ⟨c,d,e,i,_⟩ := exists_roam hF split hs hb.rat x
  exact ⟨c,i,e.ker hF.toSound ((s.rank_le_one _).lt_of_ne (s.rank_eq_one.not.mpr (fail b hb)))⟩

open Measured

theorem exists_roam_heat (ht : F.Heats s) (hr : ∀ x, s.rat (a x)) :
    ∃ H : Type, ∃ g0 : H, ∃ s0 : Grove B H, ∃ run : H → B →ₐ[k] d.R,
      run g0 = a ∧ (∀ g, F.Roam s a (run g)) ∧
      (∀ g x, s0.size g x = s.rank (run g x)) ∧
      (∀ g x, x ∈ s0.ann g ↔ run g x = 0) ∧
      GoodHeat s0 (fun g => (Reading.fixed (run g)).price (s.meter k)) := by
  let H := { b // F.Roam s a b }
  let run : H → B →ₐ[k] d.R := fun g => g.val
  obtain ⟨s0,hsize,ha,hf⟩ := exists_grove hF split run (fun g => g.prop.rat) (by
    intro g x
    obtain ⟨b,c,e,i,j⟩ := exists_roam hF split hs g.prop.rat x
    exact ⟨⟨b,g.prop.trans i⟩, ⟨c,g.prop.trans j⟩, e⟩)
  exact ⟨H,⟨a, .refl hr⟩,s0,run,rfl,fun g => g.prop,hsize,ha,
    ht _ _ (fun g => g.prop.rat) hsize (fun g x => (ha g x).mp) hf⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
