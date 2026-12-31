module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Record.Yearbook
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Collecting the annual entries

A fund preserves its lower cuts, so in each year these cuts pass
into the total cut with only vanishing expenses (uniformly over
entries). The same is then true of the collected seed entries,
whence their images in the step land exactly in the cut.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open PIT Supply Filter Tablet
open scoped Ac Topology

variable {I : Type} {M : Machine I} {b : Farm M}

lemma null (h : b.Fair) : ∃ η : I → ℝ, (∀ i, 0 < η i) ∧ Tendsto η b.U.f (𝓝 0) := by
  obtain ⟨l,g⟩ := h.aboard.stock.has_heading
  exact ⟨fun i => 1 / ((l i).n + 1), fun _ => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp g.1⟩

lemma annual {A : I → Type} (a : ∀ i, A i) {p : ∀ i, A i → Prop} {F : Filter I}
    (h : ∀ᶠ i in F, ∃ f, p i f) :
    ∃ f : ∀ i, A i, ∀ᶠ i in F, p i (f i) := by
  classical
  let f i := if k : ∃ x, p i x then k.choose else a i
  exact ⟨f,h.mono fun _ k => by simp only [f,dite_eq_left k]; exact k.choose_spec⟩

variable [Serre.Available.{0}]

lemma expense (fair : b.Fair)
    {u v : Batch M.N} {S : Sb (b.val u)} {T : Sb (b.val v)} {s t}
    (H : Record S s) (K : Record T t)
    (h : ∀ f : Tape M u v, (b.map f).push S ≤ T) :
    ∃ d : I → ℝ, Tendsto d b.U.f (𝓝 0) ∧
      ∀ i f, (len _).rk ((s i).incl ≫ₐ read (b.p i) f ≫ₐ (t i).proj) ≤ d i := by
  obtain ⟨η,pos,lim⟩ := null fair
  let cost i (f : Slate (u i) (v i)) := (len _).rk ((s i).incl ≫ₐ read (b.p i) f ≫ₐ (t i).proj)
  have high i : ∃ f, ∀ g, cost i g ≤ cost i f + η i := by
    have bd : BddAbove (Set.range (cost i)) := by
      use len _ (s i).obj
      rintro _ ⟨f,rfl⟩
      exact (len _).rk_le_src _
    have : Nonempty (Slate (u i) (v i)) := ⟨fun _ _ => 0⟩
    obtain ⟨f,hf⟩ : ∃ f, (⨆ g, cost i g) - η i < cost i f := by
      by_contra! p
      linarith only [ciSup_le p,pos i]
    exact ⟨f, fun g => (le_ciSup bd g).trans (sub_le_iff_le_add.mp hf.le)⟩
  choose f hf using high
  refine ⟨fun i => cost i (f i) + η i, ?_, hf⟩
  rw [← zero_add (0:ℝ)]
  exact ((H.push_le K f).mp (h f)).add lim

public abbrev transport (b : Farm M) {a g : Grain M.N} (f : Tape M a.box g.box) :
    Tape M (b.whole a) (b.whole g) := f.wr b.frozen.box

namespace Saddle

variable {n : ℕ} {s : Saddle b n} {high low : ℝ} {m : ℕ}

lemma allot (h : s.Ripe) {k} (bound : high < k) (p : b.Fund k s.g)
    {H} (recH : Record p.cut H) (j : Fin n) :
    ∃ (K : ∀ i, Sb (glow b.p (s.slow j).box i)) (d : I → ℝ), Tendsto d b.U.f (𝓝 0) ∧
      (∀ i f, (len _).rk ((K i).incl ≫ₐ read (b.p i) f ≫ₐ (H i).proj) ≤ d i) ∧
      ∀ᶠ i in b.U.f, high + d i ≤ (len _).sb (K i) := by
  obtain ⟨V,size,maps⟩ := p.lower _ _ (h.slow j)
  rw [mul_one] at size
  obtain ⟨K,recK⟩ := Record.exists_of (h.mid j) V
  obtain ⟨d,lim,q⟩ := expense h.fair recK recH maps
  have fee := recK.size.sub lim
  rw [sub_zero] at fee
  exact ⟨K,d,lim,q,(fee.eventually (le_mem_nhds (bound.trans_le size))).mono
    fun _ e => le_sub_iff_add_le.mp e⟩

public abbrev Sheet (s : Saddle b n) (j) := Tape M (s.a j).box s.g.box

public theorem collect (h : s.Ripe) (offer : ∀ᶠ i in b.U.f, s.Offer high low m i)
    {k} (bound : high < k) (p : b.Fund k s.g) :
    ∃ f : ∀ t : Fin n × Fin m, s.Sheet t.1,
      (∀ t, (b.map (b.transport (f t))).range ≤ p.cut) ∧
      low * b.h ≤ (len b.G).sb (Finset.univ.sup fun t => (b.map (b.transport (f t))).range) := by
  obtain ⟨H,recH⟩ := Record.exists_of h.last p.cut
  choose K d lim cost budget using allot h bound p recH
  obtain ⟨η,pos,error⟩ := null h.fair
  have sale : ∀ᶠ i in b.U.f, ∃ f : ∀ t : Fin n × Fin m, s.Leaf i t.1,
      (∀ t, (len _).rk (castoff (f t) ≫ₐ (H i).proj) ≤ d t.1 i + η i) ∧
      low * (b.rate i * (M.bench i).rank (b.ballast i)) ≤
        (len _).sb (Finset.univ.sup fun t => (castoff (f t)).range) := by
    filter_upwards [offer,h.placed,eventually_all.mpr budget] with i a e g
    exact register e (h.fair.aboard.full i) a (fun j => K j i) (H i)
      (fun j => cost j i) g (pos i)
  obtain ⟨f,hf⟩ := annual (fun _ _ _ _ => 0) sale
  let g (t : Fin n × Fin m) : s.Sheet t.1 := fun i => f i t
  refine ⟨g, ?_, ?_⟩
  · intro t
    rw [recH.range_le (h.first t.1)]
    have z := (lim t.1).add error
    rw [add_zero] at z
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
      (.of_forall fun _ => (len _).nonneg _) (hf.mono fun _ b => b.1 t)
  · have bnd := (Record.card h.last
      (fun t => Record.range (h.first _) h.last (b.transport (g t))) Finset.univ).size
    exact le_of_tendsto_of_tendsto (h.fair.height.const_mul low) bnd (hf.mono fun _ b => b.2)

end Saddle
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
