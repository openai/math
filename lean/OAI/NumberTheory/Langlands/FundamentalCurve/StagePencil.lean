module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired
public import Mathlib.RingTheory.Ideal.Span
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Pres
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Move
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-! # Exhibit a diffuse chart operator -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {G : Ground} {A : Arena G}
variable {k W M : Type} [Field k]

namespace Shadow

variable {P : Pool W}

theorem Model.Diffuse.motion {d : Model k P} {s x} (h : d.Diffuse s x) (p : P.Move) :
    d.Diffuse (s.map p.emb) (d.move p x) := by
  obtain ⟨e, he⟩ := p.approximate s
  rw [← d.move_congr h.mem he, ← Place.map_congr s he]
  refine ⟨d.move_mem e.val h.mem, ?_⟩
  intro q hq
  have hr : Disjoint s (s.map (e⁻¹.val * (q * e.val)).emb) := by
    rw [Place.map_mul, Place.map_mul]
    simpa only [Place.map_inv_val_val] using (Finset.disjoint_map e⁻¹.val.emb).mpr hq
  simpa only [map_sub, Model.move_mul, Model.move_val_inv_val]
    using (h.diff _ hr).map (d.move e.val)


theorem Stage.hasDiffuse_of_clear {m : M → Model k P}
    (B : Stage m) (a : M) {s : Scores A (m a).R}
    [Scores.Play (m a) s] (h : (m a).HasDiffuse s)
    (lift : ∀ i x, x ∈ (m a).onWord {i} → s.Clear x → ∃ y ∈ B.bg {i}, y a = x) :
    B.HasDiffuse a s := by
  obtain ⟨i, x, hx, hc⟩ := h
  obtain ⟨y, hy, rfl⟩ := lift _ _ hx.mem hc
  obtain ⟨p, -, hp⟩ := Stage.fresh_observable hy ∅
    (by simpa using (bot_le.trans_lt P.large))
  refine ⟨p i, hp.chart, hp.chart_mem, ?_, (s.pres_move p).clear_iff.mpr hc⟩
  simpa [moveFamily] using hx.motion p

end Shadow

namespace Wires.Frame

open Shadow

variable {w : Wires A k} {P : Pool w.Live} {d : Model k P}
variable {F : w.Frame d} {s : Scores A d.R}

theorem Good.hasDiffuse (h : F.Good s) [Scores.Play d s] (hd : d.HasDiffuse s)
    (B : Stage (fun _ : M => d)) (hc : F.HasClear B)
    (a : M) : B.HasDiffuse a s := by
  refine B.hasDiffuse_of_clear a hd ?_
  intro i x hx hx'
  obtain ⟨v, hv⟩ := P.exists_word {i}
  rw [← hv] at hx ⊢
  obtain ⟨f, rfl⟩ := h.exists_put v hx
  exact ⟨_, hc v f ((h.pres v).clear_iff.mp hx'), rfl⟩

end Wires.Frame
end OAI.NumberTheory.Langlands.FundamentalCurve
end

/-! # Pencil a tuple on a chart -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

namespace LeftCover

variable {R : Type*} [Semiring R] {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem reindex {f : ι → R} (h : LeftCover f) (e : ι' ≃ ι) :
    LeftCover (f ∘ e) :=
  let ⟨g,hg⟩ := h
  ⟨g ∘ e, (e.sum_comp (fun i => g i * f i)).trans hg⟩

theorem of_unit (f : ι → R) {i} (h : IsUnit (f i)) : LeftCover f := by
  classical
  refine ⟨fun j => if j = i then ↑(h.unit⁻¹) else 0, ?_⟩
  simp

end LeftCover

namespace Stage

variable {k W M : Type} [Field k] {P : Pool W}
variable {m : M → Model k P}
variable {G : Ground} {A : Arena G}
variable (B : Stage m)

@[expose] def tanSections (a : M) {s : Scores A (m a).R} [Scores.Play (m a) s]
    (p : A.Pt) (h : ∀ x, s.StrictAt p (B.read a x)) :
    B.Chart →ₐ[k] (m a).R where
  toFun x := s.tan p (B.read a x)
  map_one' := by rw [map_one, s.tan_one]
  map_zero' := by rw [map_zero, s.tan_zero]

  map_mul' x y := by rw [map_mul]; exact s.mul.tan (h _) (h _)
  map_add' x y := by rw [map_add]; exact s.tan_add (h _) (h _)
  commutes' c := by rw [AlgHom.commutes]; exact s.tan_clear _ (s.clear_algebraMap c)

variable {ι : Type} [Fintype ι]

theorem common_support (f : ι → B.Chart) : ∃ S, ∀ i, f i ∈ B.word S := by
  classical
  choose S h using fun i => (f i).cover
  exact ⟨Finset.univ.biUnion S, fun i =>
    B.word_mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) (h i)⟩

/-- Given a single-row BG parameter: find an element of the ideal
of the tuple, a unit wherever the parameter is clear diffuse,
the chart strict and the tuple left-unimodular (testing tangents). -/
theorem exists_pencil (f : ι → B.Chart) {i z} (hz : z ∈ B.bg {i}) :
    ∃ x ∈ Ideal.span (Set.range f), ∀ {G : Ground} {A : Arena G}
      (a : M) {s : Scores A (m a).R} [Scores.Play (m a) s] [(m a).Pencils],
      (m a).Diffuse {i} (z a) → s.Clear (z a) → ∀ p,
      (∀ y, s.StrictAt p (B.read a y)) →
      LeftCover (fun j => s.tan p (B.read a (f j))) →
      IsUnit (s.tan p (B.read a x)) := by
  obtain ⟨S,hS⟩ := B.common_support f
  obtain ⟨q,hq,ht⟩ := fresh_observable hz (S : Set _)
    (Cardinal.mk_lt_aleph0.trans_le P.aleph0_le)
  let e := (Fintype.equivFin ι).symm
  refine ⟨∑ j : Fin (Fintype.card ι), ht.chart ^ (j : ℕ) * f (e j),
    Submodule.sum_mem _ (fun _ _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,rfl⟩)), ?_⟩
  intro G A a s _ _ hd hc p hp hl
  let t := B.tanSections a p hp
  have diff : (m a).Diffuse {q i} (t ht.chart) := by
    change (m a).Diffuse _ (s.tan p ((m a).move q (z a)))
    rw [s.tan_clear _ ((s.pres_move q).clear_iff.mpr hc)]
    simpa using hd.motion q
  change IsUnit (t (_ : B.Chart))
  simp only [map_sum,map_mul,map_pow]
  refine (m a).diffuse_unit diff
    (Finset.disjoint_singleton_left.mpr (show _ ∉ S from hq))
    _ ?_ (fun _ _ => (Commute.all _ _).map t) (hl.reindex e)
  exact fun j => s.tan_word (hp _) (B.valid ((B.mem_word _ _).mp (hS (e j))).bg a)

theorem HasDiffuse.pencil {B : Stage m} {a : M} {s : Scores A (m a).R}
    [Scores.Play (m a) s] [(m a).Pencils] (h : B.HasDiffuse a s)
    (hs : ∀ x, s.Strict (B.read a x))
    (f : ι → B.Chart) :
    ∃ x ∈ Ideal.span (Set.range f), ∀ p,
      LeftCover (fun i => s.tan p (B.read a (f i))) →
        IsUnit (s.tan p (B.read a x)) := by
  obtain ⟨i,z,hz,hd,hc⟩ := h
  obtain ⟨x,hx,h⟩ := B.exists_pencil f ((B.mem_word _ _).mp hz).bg
  exact ⟨x,hx,fun p => h a hd hc p (fun y => (hs y).strictAt p)⟩

theorem span_eq_top_of_cover {d : Model k P} {s : Scores A d.R}
    [Scores.Play d s] [d.Pencils] (B : Stage (fun _ : M => d))
    (supply : d.HasDiffuse s)
    (clear : ∀ i x, x ∈ d.onWord {i} → s.Clear x → (fun _ => x) ∈ B.bg {i})
    (strict : ∀ a x, s.Strict (B.read a x))
    (unit : ∀ x, (∀ a p, IsUnit (s.tan p (B.read a x))) → IsUnit x)
    (f : ι → B.Chart)
    (cover : ∀ a p, LeftCover (fun i => s.tan p (B.read a (f i)))) :
    Ideal.span (Set.range f) = ⊤ := by
  obtain ⟨i,z,hd,hc⟩ := supply
  obtain ⟨x,hx,h⟩ := B.exists_pencil f (clear i z hd.mem hc)
  exact Ideal.eq_top_of_isUnit_mem _ hx (unit x fun a p =>
    h a hd hc p (fun y => (strict a y).strictAt p) (cover a p))
