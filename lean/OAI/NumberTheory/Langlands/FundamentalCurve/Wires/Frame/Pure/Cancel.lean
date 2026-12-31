module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Canceling a full idempotent at other models
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {M : Type} {m : M → Model k P}

namespace Wires.Frame

variable {B : Stage m} {a : M} {F : W.Frame (m a)} {ok : Allowed W.C}

theorem Pure.inj' (hp : F.Pure B a ok) {s t x y} (hx : x ∈ B.bg s) (hy : y ∈ B.bg t)
    (h : x a = y a) : x = y :=
  hp.inj (s := s ∪ t) (B.mono Finset.subset_union_left hx)
    (B.mono Finset.subset_union_right hy) h

theorem Pure.cancel [W.Laws] (hp : F.Pure B a ok) (hint : W.ClearRoom)
    (hF : F.Sound) (u : P.Word) {Y : W.C} (hY : 0 < W.size Y)
    (c : Corner u.obj Y) (hc : c.Valid (fun _ _ => W.score.Strict))
    {x} (hx : x ∈ B.bg u.rows) (hex : x a = F.put u c.e)
    {b : M} {s y} (hy : y ∈ (m b).onWord s) (hs : Disjoint s u.rows)
    (hz : x b * y = 0) : y = 0 := by
  obtain ⟨S,hfull⟩ := full hint c hc hY
  obtain ⟨i,hi,hd⟩ := P.fresh_finset (s ∪ u.rows) S
  have dis : Disjoint u.rows (P.single S i hi).rows := by
    simpa using (show i ∉ u.rows from fun h => hd (Finset.mem_union_right _ h))

  let v := u.pair _ dis
  have dvs : Disjoint v.rows s := by
    rw [show v.rows = _ from Pool.Word.rows_pair ..]
    exact Finset.disjoint_union_left.mpr ⟨hs.symm, by
      simpa using (show i ∉ s from fun h => hd (Finset.mem_union_left _ h))⟩
  let good (f : Mor v.obj v.obj) :=
    ∃ w ∈ B.bg v.rows, w a = F.put v f ∧ w b * y = 0
  suffices good (aid v.obj) by
    obtain ⟨w,hw,he,hy⟩ := this
    have : w = 1 := hp.inj hw (B.bg _).one_mem (he.trans (hF.aid v))
    rwa [this, Pi.one_apply, one_mul] at hy
  refine hfull good ?_ ?_
  · rintro f g ⟨t,ht,he,hz⟩ ⟨w,hw,hew,hzw⟩
    exact ⟨t+w, (B.bg _).add_mem ht hw, by rw [Pi.add_apply, he, hew, hF.add],
      by rw [Pi.add_apply, add_mul, hz, hzw, add_zero]⟩
  · intro f g hf hg
    obtain ⟨t,ht,he⟩ := (hp.image v _).mpr (hp.strict hf)
    obtain ⟨w,hw,hew⟩ := (hp.image v _).mpr (hp.strict hg)
    have hxv := B.mono (show u.rows ⊆ v.rows from by
      rw [show v.rows = _ from Pool.Word.rows_pair ..]; exact Finset.subset_union_left) hx
    refine ⟨w * x * t, (B.bg _).mul_mem ((B.bg _).mul_mem hw hxv) ht, ?_, ?_⟩
    · rw [Pi.mul_apply, Pi.mul_apply, hew, he, hex, hF.seq, hF.seq, hF.pair, hF.aid, mul_one]
    · rw [Pi.mul_apply, Pi.mul_apply, mul_assoc,
        ((m b).commute (B.valid ht b) hy dvs).eq,
        ← mul_assoc, mul_assoc (w b) (x b) y, hz, mul_zero, zero_mul]
