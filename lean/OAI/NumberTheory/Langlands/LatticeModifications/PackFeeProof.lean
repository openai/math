module

public import OAI.NumberTheory.Langlands.LatticeModifications.PackFeeAPI.PackFee
import OAI.NumberTheory.Langlands.LatticeModifications.RelPicBins
import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Pass.BillBasic

/-! # Packing fee calculation -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG _root_.OAI.NumberTheory.Langlands.Witt Cable

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]

namespace Shelf

variable {X : Space k} {G : GD X}
  {n m : ℕ} {E L : Type} (r : Shelf (Fin n) m E L)

private abbrev Index := (L × E) ⊕ {j // j ∉ Set.range r.col}

private def width : Index r → ℕ
| .inl _ => m
| .inr _ => 1

private def idx : (Σ i, Fin (width r i)) → Fin n
| ⟨.inl (l, e), j⟩ => r.strip l e j
| ⟨.inr j, _⟩ => j.val

private def bins : Lat.Bins (width r) n where
  col := Equiv.ofBijective (idx r) (by
    constructor
    · rintro ⟨(⟨l, e⟩|⟨i, hi⟩), x⟩ ⟨(⟨l', e'⟩|⟨j, hj⟩), y⟩ h
      · cases r.col.injective h; rfl
      · exact (hj ⟨_, h⟩).elim
      · exact (hi ⟨_, h.symm⟩).elim
      · cases h; cases Subsingleton.elim (α := Fin 1) x y; rfl
    · intro j
      by_cases h : j ∈ Set.range r.col
      · obtain ⟨⟨l, e, i⟩, rfl⟩ := h
        exact ⟨⟨.inl (l, e), i⟩, rfl⟩
      · exact ⟨⟨.inr ⟨j, h⟩, (0 : Fin 1)⟩, rfl⟩)

section
variable {R : Type} [CommRing R] (x : L → Gauge m E (Laurent p R))

private def mat : (i : Index r) → MatUnit (width r i) (Ghost p R)
| .inl (l, e) => Gauge.im e (x l)
| .inr _ => 1

private lemma chop (v : Lat.Vec p n R) (i : Index r) :
    (bins r).chop (MatUnit.aut (Gauge.im () (r.pack x)) v) i =
      MatUnit.aut (mat r x i) ((bins r).chop v i) := by
  let X l := Gauge.map (algebraMap _ (Ghost p R)) (x l)
  have h : Gauge.im () (r.pack x) = r.fill X := r.map_fill ..
  rw [h]
  funext j
  rcases i with ⟨l, e⟩ | ⟨i, hi⟩
  · exact r.matrix_mul_apply (fun l => Gauge.matrix (X l)) (Matrix.of fun i (_ : Unit) => v i) l e j ()
  · rw [mat, map_one]
    show ∑ j, (r.fill X).val i j * v j = v i
    simp [r.fill_row _ hi]

end

private def blank : (GhostSystem.trivial p G 1).Lat where
  atPt _ := Lat.std ..
  map _ _ := Lat.map_std _
  act _ := Lat.gauge_one _

variable {a b : L → Socket p G m E} (v : ∀ l, Pass (a l) (b l))

private def sys (a : L → Socket p G m E) :
    (i : Index r) → GhostSystem p G (width r i)
| .inl (l, e) => (a l).system e
| .inr _ => GhostSystem.trivial ..

private lemma streams : (bins r).Streams (sys r a) ((r.packSocket a).system ()) where
  comm g v i := by
    have h := chop r (fun l => (a l).wire g) v i
    rcases i with ⟨_, _⟩ | _ <;> exact h

private def source (a : L → Socket p G m E) : (i : Index r) → (sys r a i).Lat
| .inl (l, e) => (a l).std e
| .inr _ => blank

private def target : (i : Index r) → (sys r a i).Lat
| .inl (l, e) => (v l).rel e
| .inr _ => blank

section

variable [Fintype (Index r)]

private lemma std_eq :
    (r.packSocket a).std () = (streams r).pack (source r a) := by
  apply GhostSystem.Lat.ext
  intro A _ x
  have h i : (source r a i).atPt x = Lat.std .. := by
    rcases i with ⟨_, _⟩ | _ <;> rfl
  dsimp only [Lat.Bins.Streams.pack]
  simp_rw [h, Lat.Bins.fill_std]
  rfl

private lemma rel_eq :
    (r.packPass v).rel () = (streams r).pack (target r v) := by
  apply GhostSystem.Lat.ext
  intro A _ x
  let T l := (v l).T x
  have h i : (target r v i).atPt x = Lat.gauge (mat r T i) (Lat.std ..) := by
    rcases i with ⟨_, _⟩ | _
    · rfl
    · exact (Lat.gauge_one _).symm
  dsimp only [Lat.Bins.Streams.pack]
  simp_rw [h]
  rw [← Lat.Bins.gauge_fill _ _ _ _ (chop r T), Lat.Bins.fill_std]
  rfl

end

private lemma pack_fee [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
    [RelPicAPI p k] [Fintype L] [Fintype E]
    {w : ℕ} (hv : ∀ l, (v l).Narrow w) :
    (r.packPass v).fee = ∑ l, (v l).fee := by
  classical
  have d i : (target r v i).Near (source r a i) := by
    rcases i with ⟨l, e⟩ | _
    · exact (hv l).near e
    · exact GhostSystem.Lat.Near.refl _
  rw [Pass.fee, Fintype.sum_unique, Pass.post, std_eq, rel_eq, (streams r).relPic d,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_zero (f := fun j => (target r v (.inr j)).relPic (source r a _))
    (fun _ _ => GhostSystem.Lat.relPic_self _), add_zero]
  rfl

end Shelf

public theorem packFeeAPI [RelPicAPI p k] : PackFeeAPI p k where
  pack r _ _ _ _ hv := r.pack_fee _ hv

end OAI.NumberTheory.Langlands.LatticeModifications
