module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Occurrence
public import OAI.NumberTheory.Langlands.AG.SheetsCard
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.ChowPoint

public section
open CategoryTheory Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)}
  {x y : pt k ⟶ marked p k σ w} {a b t l : ℕ}

private lemma ext {X : Space k} (x y : pt k ⟶ X)
    (e : x.app (A := baseAlg k) default = y.app default) :
    x = y :=
  Space.hom_ext fun _ _ =>
    (x.naturality (fromBase _) default).trans
      ((congrArg _ e).trans (y.naturality ..).symm)

private lemma bounded_name (y : pt k ⟶ marked p k σ w) :
    ∃ b, marked.MapsBounded y b := by
  obtain ⟨b,h⟩ := marked.piece_covers (y.app (A := baseAlg k) default)
  exact ⟨b, fun A z => by
    rw [show z = (pt k).map (fromBase A) default from rfl, y.naturality]
    exact (marked.piece ..).map _ h⟩

private lemma on_disc (hx : marked.MapsBounded x a) :
    ptMap x (basePt k) ∈ marked.disc a :=
  ⟨ptMap (bounded.lift hx) (basePt k), by rw [← ptMap_comp, bounded.lift_ι]⟩

variable [Finite E]

private lemma realized (y : pt k ⟶ marked p k σ w) :
    ∃ d, names d y :=
  ⟨_, ((taut ⊤ ⊤ y).app (A := baseAlg k) default).property⟩

private lemma overlap (hx : marked.MapsBounded x a) (hy : marked.MapsBounded y b)
    {i} (h : x ≫ marked.translate i w = y) :
    i.gauge.Bounded (↑(a+b : ℕ)) :=
  marked.bound_overlap (on_disc hx) (by rw [← ptMap_comp, h]; exact on_disc hy)


omit [Finite E] in
private lemma self_circle (i : J p k n σ) :
    i ∈ circle t i := by
  simp [circle]

variable [J.Valid p k n σ]

private lemma open_circle (i : J p k n σ) :
    IsOpen (circle t i) :=
  (J.isCO_congruence ..).isOpen.preimage (continuous_const.mul continuous_id)

private lemma spray (hx : marked.MapsBounded x a)
    (d : Full p k n E σ w) (h : names d y) (s : Spots x t l d) :
    (IsCompact (carriers x y) ∧ IsOpen (carriers x y)) ∧
    (sheetsAt x t l d).Finite ∧
    (shed t l ∘ reel d) ⁻¹' (sheetsAt x t l d) = carriers x y ∧
    ∀ z ∈ sheetsAt x t l d, ∃ i, {j | shed t l (reel d j) = z} = circle t i := by
  let f := shed t l ∘ reel d
  have match_i (i : J p k n σ) :
      f i ∈ sheetsAt x t l d ↔ i ∈ carriers x y :=
    (s.match_iff _).symm.trans ⟨fun e => ext _ _ (e.trans h), fun e =>
      (congrArg (fun g => Hom.app g default) (show x ≫ _ = y from e)).trans h.symm⟩
  have coset {i} (hi : i ∈ carriers x y) (j) :
      f i = f j ↔ j ∈ circle t i :=
    s.coset ((s.match_iff i).mpr ((match_i i).mpr hi)) j

  have incl {i} (hi : i ∈ carriers x y) : circle t i ⊆ carriers x y :=
    fun j hj => (match_i j).mp (by rw [← (coset hi j).mpr hj]; exact (match_i i).mpr hi)
  have closed : IsClosed (carriers x y) := by
    refine ⟨isOpen_iff_forall_mem_open.mpr fun i hi =>
      ⟨circle t i, fun j hj ej => hi (incl ej ?_), open_circle i, self_circle i⟩⟩
    simpa [circle] using (J.congruence p k n σ t).inv_mem (show i⁻¹ * j ∈ _ from hj)
  obtain ⟨b,hy⟩ := bounded_name y
  have compact := (J.compact_bounded _).of_isClosed_subset closed (fun _ => overlap hx hy)
  refine ⟨⟨compact, isOpen_iff_forall_mem_open.mpr fun i hi =>
    ⟨_,incl hi,open_circle i,self_circle i⟩⟩, ?_,Set.ext match_i, ?_⟩
  · obtain ⟨u,hu⟩ := compact.elim_finite_subcover
      (fun i : carriers x y => circle t i.val) (fun i => open_circle i.val)
      (fun i hi => Set.mem_iUnion.mpr ⟨⟨i,hi⟩,self_circle i⟩)
    refine (u.finite_toSet.image (fun i => f i.val)).subset ?_
    intro z hz
    obtain ⟨i,rfl⟩ := s.all z hz.1 hz.2
    obtain ⟨j,hj,g⟩ := Set.mem_iUnion₂.mp (hu ((match_i i).mp hz))
    exact ⟨j,hj,(coset j.property i).mpr g⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := s.all z hz.1 hz.2
    exact ⟨i, Set.ext fun j => eq_comm.trans (coset ((match_i i).mp hz) j)⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [MarkerOrientation p k n E]
  [Refinery p k n E] [FlatBasic k] [AffineEtaleAPI k] [ChowModelAPI k]
  [Grass.API]
variable (p k n E σ w)

lemma occurrence [IsAlgClosed k] [PointMarkerAPI p k n E] [MarkerAPI p k n E] :
    Occurrence p k n E σ w where
  realizes y := ⟨bounded_name y, realized y⟩
  named d :=
    ⟨⟨fun _ => (marked ..).map (fromBase _) ((result ..).app d), fun _ _ => by
      rw [← Space.map_comp, fromBase_comp]⟩, ((marked ..).map_id _).symm⟩
  lift r hx z :=
    PointMarkerAPI.lift_full (K := k) r _ (by rw [z.property]; exact hx _)
  illuminates := by
    intro x y a t l r hx
    obtain ⟨d,h⟩ := realized y
    have s := spotted r hx
    refine ⟨(spray hx d h (s d)).1,fun d h => (spray hx d h (s d)).2,?_⟩
    intro b hy
    filter_upwards [eventually_ge_atTop (MarkRange.threshold w b),
      eventually_ge_atTop (t+(a+b)+(a+b))] with s hs u
    filter_upwards [eventually_ge_atTop (MarkRange.level b s),
      eventually_ge_atTop l] with m hm v
    have r' := MarkRange.level_iff.mpr ⟨hs,Nat.cast_le.mpr hm⟩
    refine ⟨r',v,?_⟩
    intro i e
    have g : i.Stamp s t := ⟨_,overlap hx hy e,by exact_mod_cast u⟩
    have z := Refinery.stamp r' hy (closed _) (r.increase (Nat.cast_le.mpr v)) hx (closed _) g e
    exact ⟨_,z,(sheets_maps z.finite z.etale).1,fun d h => sheet d e h g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
