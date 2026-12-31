module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Replay
public import OAI.NumberTheory.Langlands.FundamentalCurve.CornerBasic

/-!
# Rectangular compression
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable (F : W.Frame d)

/-- Coherence hypothesis: rectangular compression on wires is consistent
on enlarging or changing the spectator. -/
def Rect : Prop :=
  ∀ (u z : P.Word) (c : Corner u.obj z.obj),
    ∃ r : d.R → d.R, ∀ (t : P.Word) hu hz f,
      r (F.put (u.pair t hu) f) =
        F.put (z.pair t hz) ((c.pad t.obj).read f)

/-- A word on precisely the remaining spectator positions. -/
theorem spectator (u : P.Word) (s : Finset P.I) :
    ∃ (t : P.Word) (hu : Disjoint u.rows t.rows),
      t.rows = s \ u.rows ∧ s ⊆ (u.pair t hu).rows := by
  obtain ⟨t,ht⟩ := P.exists_word (s \ u.rows)
  refine ⟨t, by rw [ht]; exact Finset.disjoint_sdiff, ht, ?_⟩
  rw [Pool.Word.rows_pair, ht]
  intro i hi
  exact Finset.mem_union.mpr ((em (i ∈ u.rows)).imp_right
    (fun hn => Finset.mem_sdiff.mpr ⟨hi, hn⟩))

variable {F}

theorem Sound.put_pad (hF : F.Sound) (u t : P.Word) (hu) (f : Mor u.obj u.obj) :
    F.put (u.pair t hu) (f ▷ₐ t.obj) = F.put u f := by
  rw [hF.pair, hF.aid, mul_one]

theorem Sound.put_pad_left (hF : F.Sound) (u t : P.Word) (hu) (f : Mor t.obj t.obj) :
    F.put (u.pair t hu) (u.obj ◁ₐ f) = F.put t f := by
  rw [hF.pair, hF.aid, one_mul]

theorem Rect.canReplay (rect : F.Rect) (hF : F.Sound) :
    CanReplay Subtype.val d F.put := by
  intro R _ _ ρ p u z c _ fresh respect
  obtain ⟨r,hr⟩ := rect u z c
  let α := (d.move p).comp ρ
  have dz (s : Finset P.I) : Disjoint z.rows (s.map p.emb) := by
    rw [Finset.disjoint_right]
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact fresh j
  have fixed {s : Finset P.I} {x : R} (hx : ρ x ∈ d.onWord s)
      (hu : Disjoint (s.map p.emb) u.rows) : r (α x) = α x := by
    have hx' : α x ∈ d.onWord (s.map p.emb) := d.move_mem p hx
    have hz := dz s
    obtain ⟨t,ht⟩ := P.exists_word (s.map p.emb)
    rw [← ht] at hx' hu hz
    obtain ⟨f,he⟩ := hF.exists_put t hx'
    rw [← he, ← hF.put_pad_left u t hu.symm, hr t _ hz,
      Corner.pad_read_right, hF.put_pad_left, hF.put_pad_left]
  have fixed_scalar (a : k) : r (α (algebraMap k R a)) = algebraMap k d.R a := by
    rw [fixed (s := ∅), α.commutes]
    · rw [ρ.commutes]
      exact (d.onWord ∅).algebraMap_mem a
    · simp
  have joint (x y : R) :
      ∃ (t : P.Word) (hu : Disjoint u.rows t.rows) (_ : Disjoint z.rows t.rows)
        (f g : Mor (u.obj ⊗ₒ t.obj) (u.obj ⊗ₒ t.obj)),
        α x = F.put (u.pair t hu) f ∧ α y = F.put (u.pair t hu) g := by
    obtain ⟨s,hx⟩ := d.cover (ρ x)
    obtain ⟨v,hy⟩ := d.cover (ρ y)
    obtain ⟨t,hu,ht,hsub⟩ := spectator u ((s ∪ v).map p.emb)
    obtain ⟨f,hf⟩ := hF.exists_put (u.pair t hu) (d.mono hsub (d.move_mem p
      (d.mono Finset.subset_union_left hx)))
    obtain ⟨g,hg⟩ := hF.exists_put (u.pair t hu) (d.mono hsub (d.move_mem p
      (d.mono Finset.subset_union_right hy)))
    exact ⟨t, hu, by rw [ht]; exact (dz _).mono_right Finset.sdiff_subset,
      f, g, hf.symm, hg.symm⟩
  let σ : R →ₐ[k] d.R := {
    toFun := fun x => r (α x)
    commutes' := fixed_scalar
    map_one' := by simpa only [map_one] using fixed_scalar 1
    map_zero' := by simpa only [map_zero] using fixed_scalar 0
    map_add' := by
      intro x y
      obtain ⟨t,hu,hz,f,g,hx,hy⟩ := joint x y
      rw [map_add, hx, hy, ← hF.add, hr t hu hz, hr t hu hz, hr t hu hz,
        Corner.read_add, hF.add]
    map_mul' := by
      intro x y
      obtain ⟨t,hu,hz,f,g,hx,hy⟩ := joint x y
      rw [map_mul, hx, hy, ← hF.seq, hr t hu hz, hr t hu hz, hr t hu hz, ← hF.seq]
      apply congrArg (F.put (z.pair t hz))
      rcases respect with h|h
      · apply Corner.IsSub.read_seq
        unfold Corner.IsSub
        apply hF.inj (u.pair t hu)
        rw [hF.seq, hF.seq, hF.seq, Corner.pad_e, hF.put_pad, ← hy]
        exact h y
      · apply Corner.IsQuot.read_seq
        unfold Corner.IsQuot
        apply hF.inj (u.pair t hu)
        rw [hF.seq, hF.seq, hF.seq, Corner.pad_e, hF.put_pad, ← hx]
        exact h x
  }
  refine ⟨σ, fresh, ?_, ?_, fun hx h => fixed hx h⟩
  · intro x t hu hz f he
    exact (congrArg r he).trans (hr t hu hz f)
  · intro x s hx
    obtain ⟨t,hu,ht,hsub⟩ := spectator u (s.map p.emb)
    obtain ⟨f,hf⟩ := hF.exists_put (u.pair t hu) (d.mono hsub (d.move_mem p hx))
    have hz : Disjoint z.rows t.rows := by rw [ht]; exact (dz _).mono_right Finset.sdiff_subset
    change r (d.move p (ρ x)) ∈ _
    rw [← hf, hr t hu hz, ← ht, ← Pool.Word.rows_pair z t hz]
    exact hF.mem _ _
