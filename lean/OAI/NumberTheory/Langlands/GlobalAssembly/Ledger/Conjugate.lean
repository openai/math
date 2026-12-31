module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger.Lift

/-!
# Uniqueness in comparison
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly.Ledger

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {D W : Type} [Group D] [Group W] [TopologicalSpace W]
  {B : Ledger W} [GlobalFormation] (t : B.Target)

include t

/-- Two maps are conjugate if they agree on Galois and on class maps.
The target can be split, or more generally compact modulo central elements
over the Galois identity. -/
theorem conjugate [IsTopologicalGroup W] [T2Space W]
    {S : Set W} (cp : IsCompact S)
    (c : ∀ z, ∃ y ∈ S, B.gal y = B.gal z ∧ ∀ x, y*x/y = z*x/z)
    (l r : D →* W)
    (g : ∀ x, B.gal (l x) = B.gal (r x))
    (m : ∀ {F : GObj} (f : High F), ∃ (E : GObj) (h : High E), h.range ≤ f.range ∧
      ∀ x, l x ∈ B.over h.toArrow →
        B.mark h.toArrow (l x) = B.mark h.toArrow (r x)) :
    ∃ y, B.gal y = 1 ∧ ∀ x, y * l x / y = r x := by
  let diff (y x) := y * l x / y / r x
  have step {F : GObj} (f : High F) :
      ∃ y ∈ S, y ∈ B.over f.toArrow ∧ ∀ x,
        diff y x ∈ B.over f.toArrow ∧ B.mark f.toArrow (diff y x) = 1 := by
    obtain ⟨E,h,le,e⟩ := m f
    let p := (B.proj h).comp l
    have pr (x) : B.proj h (r x) = B.proj h (l x) := congrArg h.q (g x).symm
    have := h.fin.gal
    have van := (P.fundamental h p.range.subtype Subtype.val_injective).vanH1
    have em (x) (hx : p.rangeRestrict x = 1) :
        (t.rel h).ψ (l x) = (t.rel h).ψ (r x) :=
      e x ((B.one_iff ..).mp (congrArg Subtype.val hx))
    obtain ⟨z,z1,cz⟩ := (t.rel h).exists_conjugator (t.onto_rel h) p.rangeRestrict
      p.range.subtype p.rangeRestrict_surjective van l r (fun _ => rfl) pr em
    obtain ⟨y,ys,gy,ey⟩ := c z
    have y1 : B.proj h y = 1 := (congrArg h.q gy).trans z1
    refine ⟨y,ys,B.mono le ((B.one_iff ..).mp y1),fun x => ?_⟩
    have mem : diff y x ∈ B.over h.toArrow :=
      (B.one_iff ..).mp (by
        unfold diff
        rw [map_div,map_div,map_mul,y1,pr,one_mul,div_one,div_self'])
    refine ⟨B.mono le mem,?_⟩
    obtain ⟨a,ea⟩ := f.toArrow.factors _ le
    have mark : B.mark h.toArrow (diff y x) = 1 := by
      rw [show diff y x = z * l x / (r x * z) by rw [div_mul_eq_div_div_swap,← ey]]
      exact cz x
    rw [t.coherent (B.high f) (B.high h) a ea _ mem,mark,map_one]
  obtain ⟨T⟩ := exists_atlas P Q
  choose y ys ym yd using fun n => step (T.f n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z,-,hz⟩ := cp.ultrafilter_le_nhds (U.map y)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall ys)))
  change Tendsto y (U : Filter ℕ) (𝓝 z) at hz
  refine ⟨z,tendsto_nhds_unique ((B.gal.continuous.tendsto _).comp hz)
    ((gal_small T ym).mono_left le),fun x => div_eq_one.mp ?_⟩
  have s := t.small T (fun n => yd n x)
  exact tendsto_nhds_unique (((hz.mul tendsto_const_nhds).div' hz).div' tendsto_const_nhds)
    (s.mono_left le)

end OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
