module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Integral
public import OAI.NumberTheory.RankCircuits.LT.Amp.BankDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2

structure Display (R : Type) [CommRing R] [TopologicalSpace R]
    {ι : Type} (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)] where
  get (i : ι) : R →+* S i
  int (i : ι) : Subring (S i)
  ext {x y} : (∀ i, get i x = get i y) → x = y
  fill (x : ∀ i, S i) : (∀ᶠ i in cofinite, x i ∈ int i) → ∃ g, ∀ i, get i g = x i
  tendsto {α : Type} {l : Filter α} {f : α → R} {g : R} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => get i (f a)) l (𝓝 (get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, get p.2 (f p.1) ∈ int p.2

namespace Display

variable {R : Type} [CommRing R] [TopologicalSpace R]
    {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, TopologicalSpace (S i)]
    (d : Display R S)

section

variable {U : ∀ i, Subgroup (GL2 (S i))}
  (e : ∀ᶠ i in cofinite, U i = GL.integral (d.int i))
include e

lemma fillG (x : ∀ i, GL2 (S i)) (h : ∀ᶠ i in cofinite, x i ∈ U i) :
    ∃ g, ∀ i, GL2.map (d.get i) g = x i := by
  have p : ∀ᶠ i in cofinite, x i ∈ GL.integral (d.int i) :=
    (h.and e).mono fun i hi => hi.2 ▸ hi.1
  simp only [GL.mem_integral, eventually_and] at p
  obtain ⟨a,ha⟩ := d.fill _ p.1
  obtain ⟨b,hb⟩ := d.fill _ p.2.1
  obtain ⟨c,hc⟩ := d.fill _ p.2.2.1
  obtain ⟨z,hz⟩ := d.fill _ p.2.2.2.1
  obtain ⟨j,hj⟩ := d.fill _ p.2.2.2.2
  have det : (a*z-b*c)*j = 1 :=
    d.ext fun i => by simp [ha, hb, hc, hz, hj, GL.det_invdet]
  exact ⟨⟨a,b,c,z,⟨⟨_,j,det,(mul_comm ..).trans det⟩,rfl⟩⟩,
    fun i => GL2.ext (ha i) (hb i) (hc i) (hz i)⟩

lemma tendstoG [IsTopologicalRing R] [∀ i, IsTopologicalRing (S i)]
    {α : Type} {l : Filter α} {f : α → GL2 R} {g : GL2 R} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => GL2.map (d.get i) (f a)) l (𝓝 (GL2.map (d.get i) g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, GL2.map (d.get p.2) (f p.1) ∈ U p.2 := by
  rw [eventually_congr (q := fun p => GL2.map (d.get p.2) (f p.1) ∈ GL.integral (d.int p.2)) ?_]
  · simp only [GL.tendsto, d.tendsto, map_a, map_b, map_c, map_d, GL.invdet_map, forall_and,
      GL.mem_integral, eventually_and]
    exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,i,j⟩ => ⟨⟨a,c,e,g,i⟩,b,d,f,h,j⟩,
      fun ⟨⟨a,c,e,g,i⟩,b,d,f,h,j⟩ => ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩,i,j⟩⟩
  · exact (tendsto_snd.eventually e).mono fun _ h => by rw [h]

end

open Multiplicative

variable {U : ∀ i, Subgroup (Multiplicative (S i))}
  (e : ∀ᶠ i in cofinite, U i = AddSubgroup.toSubgroup (d.int i).toAddSubgroup)

abbrev getA (i) := AddMonoidHom.toMultiplicative (d.get i).toAddMonoidHom

lemma extA {x y : Multiplicative R} (h : ∀ i, d.getA i x = d.getA i y) : x = y :=
  d.ext h

include e

lemma fillA (x : ∀ i, Multiplicative (S i)) (h : ∀ᶠ i in cofinite, x i ∈ U i) :
    ∃ g, ∀ i, d.getA i g = x i :=
  d.fill (fun i => toAdd (x i)) ((h.and e).mono fun i hi =>
    show x i ∈ AddSubgroup.toSubgroup _ from hi.2 ▸ hi.1)

lemma tendstoA {α : Type} {l : Filter α} {f : α → Multiplicative R} {g} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => d.getA i (f a)) l (𝓝 (d.getA i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, d.getA p.2 (f p.1) ∈ U p.2 :=
  (d.tendsto (f := fun i => toAdd (f i)) (g := toAdd g)).trans <|
    and_congr Iff.rfl (eventually_congr ((tendsto_snd.eventually e).mono fun _ h => by rw [h]; rfl))

end Display
end OAI.NumberTheory.RankCircuits.LT
