module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.AbelEnd

/-! # Finite words in the pool model -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}

namespace Wires

theorem eval_pos [W.Laws] (t : Shape) (lab : t.pos → W.Live) :
    0 < W.size (t.eval (fun i => (lab i).val)) := by
  induction t with
  | one => rw [Shape.eval_one, W.size_unit]; exact one_pos
  | leaf => exact (lab ()).2
  | pair t u i j =>
    rw [Shape.eval_pair, W.size_tensor]
    exact mul_pos (i (fun p => lab (.inl p))) (j (fun p => lab (.inr p)))

theorem word_pos [W.Laws] (w : P.Word) : 0 < W.size w.obj :=
  eval_pos w.ctx.shape w.ctx.lab

namespace Frame

variable {F : W.Frame d} {s : Scores A d.R}

namespace Sound

theorem cover (H : F.Sound) (x : d.R) : ∃ w f, F.put w f = x := by
  obtain ⟨s,h⟩ := d.cover x
  obtain ⟨w,rfl⟩ := P.exists_word s
  exact ⟨w,H.exists_put w h⟩

theorem zero (H : F.Sound) (w) : F.put w 0 = 0 := by
  have h := H.add w 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def putHom (H : F.Sound) (w : P.Word) : Mor w.obj w.obj →+* d.R where
  toFun := F.put w
  map_one' := H.aid w
  map_add' := H.add w
  map_zero' := H.zero w
  map_mul' _ _ := H.seq w _ _

@[simp] theorem putHom_apply (H : F.Sound) (w f) : H.putHom w f = F.put w f := rfl

theorem neg (H : F.Sound) (w f) : F.put w (-f) = -F.put w f := map_neg (H.putHom w) _

theorem sub (H : F.Sound) (w f g) : F.put w (f-g) = F.put w f - F.put w g :=
  map_sub (H.putHom w) _ _

theorem mul (H : F.Sound) (w f g) : F.put w (f*g) = F.put w f * F.put w g :=
  H.seq ..

theorem pow (H : F.Sound) (w f) (n : ℕ) : F.put w (f^n) = F.put w f ^ n :=
  map_pow (H.putHom w) _ _

end Sound

/-- Test score preservation on each word. -/
theorem Good.pres_global (H : F.Good s) {M : Type} (t : Scores A M) (i : d.R → M)
    (h : ∀ w, W.score.Pres t (W.size (Pool.Word.obj w))⁻¹ (fun f => i (F.put w f))) :
    s.Pres t 1 i where
  pos := one_pos
  rank x := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    rw [mul_one]
    exact ((h w).rank _).trans ((H.pres w).rank f).symm
  rat_iff {x} := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    exact (h w).rat_iff.trans (H.pres w).rat_iff.symm
  height {x} hx := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    have hf := (H.pres w).rat_iff.mp hx
    rw [mul_one, (H.pres w).height hf]; exact (h w).height hf
  depth p x hx := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    have hf := (H.pres w).rat_iff.mp hx
    rw [(H.pres w).depth p hf]; exact (h w).depth p hf
  tr z x hx := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    have hf := (H.pres w).rat_iff.mp hx
    rw [(H.pres w).tr z hf]; exact (h w).tr z hf
  tan {p x} hx := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    have hf := (H.pres w).strictAt_iff.mp hx
    rw [(H.pres w).tan hf]; exact (h w).tan hf
  q b x hx := by
    obtain ⟨w,f,rfl⟩ := H.toSound.cover x
    have hf := (H.pres w).strictAt_iff.mp hx
    rw [mul_one, (H.pres w).q b hf]; exact (h w).q b hf


/-- The finite-factor comparison: extending a word is the same as
whiskering and then conjugating by a clear isomorphism. -/
theorem Sound.extend [W.Laws] (H : F.Sound) (w v : P.Word) (h : w.rows ⊆ v.rows) :
    ∃ (Y : W.C) (e : IsoA (w.obj ⊗ₒ Y) v.obj),
      0 < W.size Y ∧ W.score.Clear e.hom ∧
        ∀ f, F.put w f = F.put v (e.inv ≫ₐ f ▷ₐ Y ≫ₐ e.hom) := by
  classical
  obtain ⟨u,hu⟩ := P.exists_word (v.rows \ w.rows)
  have dis : Disjoint w.rows u.rows := hu.symm ▸ Finset.disjoint_sdiff
  have heq : (w.pair u dis).rows = v.rows := by simp [hu, Finset.union_sdiff_of_subset h]
  obtain ⟨e,he,hcompat⟩ := H.same heq
  refine ⟨u.obj,e,word_pos u,he,fun f => ?_⟩
  exact (hcompat (f ▷ₐ u.obj)).trans (by rw [H.pair, H.aid, mul_one]) |>.symm
