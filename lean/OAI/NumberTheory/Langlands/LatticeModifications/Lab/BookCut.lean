module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.BUP.UltraHom
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Representing an upper piece of a Book object across a phase gap
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG CategoryTheory _root_.Filter Topology


private theorem upper_unique {C : TriCat} (P : Price C) {a b : ℝ} (ab : a < b)
    {X X' Y Z Z'} (t : C.ext X Y Z) (t' : C.ext X' Y Z')
    (x : P.High b X) (z : P.Low a Z)
    (x' : P.Ge b X') (z' : P.Low b Z') : Nonempty (X ≅ X') := by
  obtain ⟨f,g,t⟩ := t
  obtain ⟨f',g',t'⟩ := t'
  obtain ⟨i,e⟩ := P.lift t' z' x f
  obtain ⟨j,h⟩ := P.lift t z (x' ab) f'
  exact ⟨⟨i,j,P.lift_ext t (P.low_mono z (by linarith)) x (by
    rw [Category.assoc,h,e,Category.id_comp]),P.lift_ext t'
    (P.low_mono z' (p := _) (show b ≤ (b-1)+1 by linarith))
    (x' (by linarith)) (by rw [Category.assoc,e,h,Category.id_comp])⟩⟩

namespace Catalog.InPrint

open Langlands

variable {I ι : Type} {U : UFrame I} {L : Lab ι} {B : Catalog U L}
  {P : Press B.C} {d : ℕ} {z : ι → ℂ}

variable [BookLaw] (s : B.InPrint d P) (hz : z ∈ L.tube)
include s hz

private theorem approx (y : (B.K P).pre.Obj) :
    ∃ w : ∀ i, B.idx i → ℂ,
      (∀ᶠ i in U.f,
        w i ∈ (B.M i).tube ∧
        (B.M i).Le (im (B.path i z)) (im (w i)) ∧
        ∀ x, Fare.Rise (Chart.vertK d) (B.bid z i x)
          (B.scale i • ((B.A i).P.price (w i)).fare x)) ∧
      Tendsto (fun i => (B.scale i • ((B.A i).P.price (w i)).fare (y.1 i)).m) U.f
        (𝓝 ((B.print P).P.fare z ((B.K P).ob y)).m) := by
  have hx := L.tube_subset_ctube hz
  have := s.stock.ci
  obtain ⟨g,tg⟩ := UFrame.CI.exists_tendsto U
  let ε (i) := 1 / ((g i : ℝ) + 1)
  have pick (i : I) : ∃ w, B.Lot d i →
      (w ∈ (B.M i).tube ∧
       (B.M i).Le (im (B.path i z)) (im w) ∧
       ∀ x, Fare.Rise (Chart.vertK d) (B.bid z i x)
          (B.scale i • ((B.A i).P.price w).fare x)) ∧
      (B.scale i • ((B.A i).P.price w).fare (y.1 i)).m ≤ (B.bid z i (y.1 i)).m + ε i := by
    by_cases l : B.Lot d i
    case neg => exact ⟨0,fun h => (l h).elim⟩
    have b := l.safe.maps_closed hx
    have t := tendsto_lift b (B.M i).base_mem
    have a := ((l.bench.tendsto_fare b (y.1 i)).comp t).fare_m.const_mul (B.scale i)
    have e := a.eventually (ge_mem_nhds (lt_add_of_pos_right _ (show 0 < ε i by unfold ε; positivity)))
    obtain ⟨u,hu,hw,c⟩ := (eventually_mem_nhdsWithin.and
      ((t.eventually eventually_mem_nhdsWithin).and e)).exists
    refine ⟨_,fun _ => ⟨⟨hw,?_,?_⟩,c⟩⟩
    · rw [le_iff, map_add,map_smul,add_sub_cancel_left]
      exact ((mem_tube.mp (B.M i).base_mem).smul hu).nn
    · intro x
      have j := l.bench.fare_rise b ((B.M i).unit_pos.smul hu).nn x
      rw [map_smul] at j
      rw [← l.bench.fare_eq hw x]
      exact j.smul l.pos.le
  choose w h using pick
  refine ⟨w,s.stock.lot.mono fun i l => (h i l).1, ?_⟩
  have t := (s.fare hx y).fare_m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t
    (show Tendsto (fun i => (B.bid z i (y.1 i)).m + ε i) _ _ from ?_)
    (s.stock.lot.mono fun i l => ((h i l).1.2.2 (y.1 i)).le)
    (s.stock.lot.mono fun i l => (h i l).2)
  have e : Tendsto ε U.f (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tg
  simpa using t.add e

omit [BookLaw] s hz in
private theorem split_lim {F G f g : I → ℝ} {a b c}
    (h : Tendsto f U.f (𝓝 a)) (k : Tendsto g U.f (𝓝 b))
    (tot : Tendsto (F + G) U.f (𝓝 c))
    (le : ∀ᶠ i in U.f, f i ≤ F i ∧ g i ≤ G i)
    (tr : c ≤ a+b) : Tendsto F U.f (𝓝 a) := by
  have e := le_of_tendsto_of_tendsto (h.add k) tot
    (le.mono fun _ p => add_le_add p.1 p.2)
  rw [le_antisymm tr e] at tot
  have d := tot.sub k
  rw [add_sub_cancel_right] at d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h d
    (le.mono fun _ => And.left)
    (le.mono fun _ p => le_sub_iff_add_le.mpr (by simpa using p.2))

omit [BookLaw] s hz in
private theorem zero_r {f g : I → Fare} {u K p}
    (t : Tendsto f U.f (𝓝 u)) (m : Tendsto (fun i => (g i).m) U.f (𝓝 u.m))
    (r : ∀ᶠ i in U.f, Fare.Rise K (f i) (g i))
    (h : ∀ i, (g i).r p = 0) : u.r p = 0 := by
  have a := (m.mul (m.sub t.fare_m)).sqrt.const_mul K
  simp only [sub_self,mul_zero,Real.sqrt_zero] at a
  refine tendsto_nhds_unique (t.fare_r p) (squeeze_zero_norm' ?_ a)
  filter_upwards [r] with i d
  simpa [h] using (le_add_of_nonneg_left (norm_nonneg _)).trans (d.stamp p)

/-- Given a gapped two-piece decomposition of a Book object and any chosen
representative of the object, we can represent the upper piece by upper cuts
at suitable interior approximations. -/
theorem realize_upper [Price.InitialAPI] (y : (B.K P).pre.Obj)
    {a b : ℝ} (ab : a < b) {X Z}
    (t : (B.print P).C.triCat.ext X ((B.K P).ob y) Z)
    (x : ((B.print P).P.price z).High b X)
    (lo : ((B.print P).P.price z).Low a Z) :
    ∃ w : ∀ i, B.idx i → ℂ,
      (∀ᶠ i in U.f, w i ∈ (B.M i).tube ∧
        (B.M i).Le (im (B.path i z)) (im (w i))) ∧
      ∃ g : P.Bulk (fun i => ((B.A i).P.price (w i)).upper b (y.1 i)),
        Nonempty (X ≅ (B.K P).ob ⟨_,g⟩) := by
  obtain ⟨w,h,a0⟩ := approx s hz y
  refine ⟨w,h.mono fun _ p => ⟨p.1,p.2.1⟩, ?_⟩
  let A := (B.print P).P.price z
  let Q (i) := (B.A i).P.price (w i)
  let f (i) (u) := B.scale i • (Q i).fare u
  let l := fun i => (Q i).upper b (y.1 i)
  let r := fun i => (Q i).lower b (y.1 i)
  have sum (i) : (f i (y.1 i)).m = (f i (l i)).m + (f i (r i)).m := by
    simp only [f,Fare.smul_m,Price.fare_m]
    rw [(Q i).mass_split ((Q i).cut b (y.1 i)), mul_add]

  have bulk : P.Bulk l ∧ P.Bulk r := by
    obtain ⟨c,d0⟩ := exists_gt ((B.print P).P.fare z ((B.K P).ob y)).m
    obtain ⟨p,q,g⟩ := s.band y.2
    have both : ∀ᶠ i in U.f, ∀ u, u = l i ∨ u = r i →
        (B.basePrice i).Ioc (p-4*d-4*d) (q+4*d+4*d) u ∧
        (B.bid z i u).m ≤ c := by
      filter_upwards [s.stock.lot,h,g,a0.eventually (ge_mem_nhds d0)]
        with i s h g k u e
      have disp := s.bench.disp (B.M i).base_mem h.1
      have disp' := s.bench.disp h.1 (B.M i).base_mem
      constructor
      · have hl := ((Q i).cut b (y.1 i)).high_of_high (disp.high g.1)
        have low := ((Q i).cut b (y.1 i)).low_of_low (disp.low g.2)
        rcases e with rfl|rfl
        · exact ⟨disp'.high hl.1,disp'.low low.1⟩
        · exact ⟨disp'.high hl.2,disp'.low low.2⟩
      · have nn (u) : 0 ≤ (f i u).m := mul_nonneg s.pos.le ((Q i).mass_nonneg u)
        refine (h.2.2 u).le.trans (le_trans ?_ k)
        change (f i u).m ≤ (f i (y.1 i)).m
        rw [sum]
        rcases e with rfl|rfl
        · exact le_add_of_nonneg_right (nn _)
        · exact le_add_of_nonneg_left (nn _)
    have ok (u) (e : ∀ i, u i = l i ∨ u i = r i) : P.Bulk u :=
      (s.bulk hz).mpr ⟨⟨_,_,both.mono fun i h => (h _ (e i)).1⟩,
        _,both.mono fun i h => (h _ (e i)).2⟩
    exact ⟨ok l fun _ => Or.inl rfl, ok r fun _ => Or.inr rfl⟩
  refine ⟨bulk.1, ?_⟩
  let u : (B.K P).pre.Obj := ⟨l,bulk.1⟩
  let v : (B.K P).pre.Obj := ⟨r,bulk.2⟩
  let := s.valid.pre_stable
  have cut : (B.K P).pre.triCat.ext u y v :=
    (BUP.ext_iff _).mpr fun i => ((Q i).cut _ _).ext
  have tp := cut.map (B.K P).q.exact
  have lt := s.fare (L.tube_subset_ctube hz) u
  have rt := s.fare (L.tube_subset_ctube hz) v
  rw [s.bench.fare_eq hz] at lt rt a0
  have m := A.mass_triangle tp
  refine upper_unique A ab t tp x lo ?_ ?_
  · refine A.ge_iff_r.mpr fun p g =>
      zero_r lt (g := fun i => f i (l i)) ?_ (h.mono fun _ z => z.2.2 _) ?_
    · exact split_lim lt.fare_m rt.fare_m (a0.congr sum)
        (h.mono fun _ z => ⟨(z.2.2 _).le,(z.2.2 _).le⟩) m
    · intro i
      simp [f,(Q i).ge_iff_r.mp ((Q i).high_ge ((Q i).cut b (y.1 i)).high) p g,l]
  · refine A.low_iff_r.mpr fun p g =>
      zero_r rt (g := fun i => f i (r i)) ?_ (h.mono fun _ z => z.2.2 _) ?_
    · exact split_lim rt.fare_m lt.fare_m (a0.congr fun i => (sum i).trans (add_comm ..))
        (h.mono fun _ z => ⟨(z.2.2 _).le,(z.2.2 _).le⟩) (m.trans (add_comm ..).le)
    · intro i
      simp [f,(Q i).low_iff_r.mp ((Q i).cut b (y.1 i)).low p g,r]

end Catalog.InPrint
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
