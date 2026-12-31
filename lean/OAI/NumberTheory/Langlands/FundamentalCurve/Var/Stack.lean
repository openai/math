module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.GalleryBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Free
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Floor

/-!
# Permanent tabs: embeddings
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Arc

variable (D)

lemma query_tab (c) (i : A.pos) :
    D.L.query (D.tab c i) = M.pins (fun _ => i) := by
  rw [tab, D.L.query_plug, (D.staple_props _).2.1, Matrix.mul_smul, M.mul_eye]
  rfl

variable {D}

lemma loc_eq {c c' : Bonus N} {i j : A.pos} (h : D.tab c i = D.tab c' j) : i = j := by
  classical
  have : NeZero M.n := ⟨M.n_pos.ne'⟩
  have : Nontrivial M.Mat := ⟨1, 0, fun e => one_ne_zero (congrArg ModeAlg.Mat.val e)⟩
  by_contra ne
  have h' := congrArg D.L.query h
  rw [D.query_tab, D.query_tab] at h'
  have := congrArg (fun z => z i ()) h'
  simp [ModeAlg.pins, ne] at this

namespace Stack

variable {p c p' c'} (s : D.Stack m p c) (t : D.Stack n p' c')

lemma perm (j) : p (s.loc j) = true := (s.range _).mpr ⟨_, rfl⟩

lemma queries : D.L.queries m.pins = M.pins s.loc := by
  refine Matrix.ext fun i j => ?_
  rw [Meter.queries_apply, s.lab, D.query_tab]
  rfl

include s

lemma spread : D.L.AllSpread m.pins := by
  intro j
  rw [Meter.tags, s.lab]
  exact (D.staple_props _).1

lemma legal_iff (X) : D.Legal m X ↔ M.Above X p := by
  rw [M.above_iff_margin _ X s.loc.injective s.range, ← s.queries]
  exact ⟨Legal.margin, fun h => ⟨s.spread, h⟩⟩


lemma lab_injective : Function.Injective m.pins.lab := by
  intro i j h
  rw [s.lab, s.lab] at h
  exact s.loc.injective (loc_eq h)

lemma emb_ext {i i' : n.Emb m} (h : ∀ a, i.a a = i'.a a) : i = i' := by
  refine Machine.Emb.ext h fun j => s.lab_injective ?_
  rw [i.p.lab, i'.p.lab, Function.Embedding.ext h]

include t

lemma loc_emb (i : m.Emb n) (j) : t.loc (i.p j) = i.a (s.loc j) := by
  have e : n.pins.lab (i.p j) = Plug.plug i.a (m.pins.lab j) := i.p.lab j
  rw [t.lab, s.lab] at e
  exact loc_eq e

lemma emb (a : m.A.pos ↪ n.A.pos) (hp : ∀ i, p' (a i) = p i) (hc : ∀ i, c' (a i) = c i) :
    ∃ i : m.Emb n, i.a = a := by
  have this (j) : a (s.loc j) ∈ Set.range t.loc := by rw [← t.range, hp, s.perm]
  choose f hf using this
  refine ⟨⟨a, f, ?_, ?_⟩, rfl⟩
  · intro j j' h
    apply s.loc.injective
    apply a.injective
    rw [← hf, ← hf, h]
  · intro j
    change _ = Plug.plug _ (m.pins.lab j)
    rw [s.lab, t.lab, hf, hc]
    rfl


lemma pin_restrict (i : m.Emb n) (hp : ∀ a, p' (i.a a) = p a)
    {a j} (h : t.loc j = i.a a) : j ∈ Set.range i.p := by
  obtain ⟨j', rfl⟩ := (s.range a).mp (by rw [← hp, ← h, t.perm])
  exact ⟨j', t.loc.injective ((s.loc_emb t i _).trans h.symm)⟩

lemma free (i : m.Emb n) (hp : ∀ a, p' (i.a a) = p a) : D.Free i := by
  classical
  rw [D.free_iff]
  intro κ q hq
  refine ⟨(2 : ℝ) • (q * (M.entry t.loc)ᴴ), ?_, ?_⟩
  · rw [M.mul_entry] at hq ⊢
    refine Matrix.ext fun a b => ?_
    rw [submatrix_apply, Matrix.smul_apply, mul_apply, Finset.sum_eq_zero, smul_zero]
    · rfl
    intro j _
    by_cases h : i.a b = t.loc j
    · obtain ⟨k, rfl⟩ := s.pin_restrict t i hp h.symm
      rw [show q (id a) (i.p k) = 0 from congrArg (fun z => z a k) hq, zero_mul]
    · simp [h]
  · rw [t.queries, ModeAlg.pins, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      M.entry_isometry t.loc.injective, M.mul_eye, smul_smul]
    norm_num

end Stack
end Arc


namespace Book

variable {g : Gallery D} {b : Book g ι m} {b' : Book g ι n} {b'' : Book g ι d}
variable {i : m.Emb n}

lemma Into.refl (b : Book g ι m) : b.Into b (.refl _) := fun _ => rfl

lemma Into.trans {j} (h : b.Into b' i) (h' : b'.Into b'' j) :
    b.Into b'' (i.trans j) := fun _ => (h' _).trans (h _)

lemma Into.reindex (h : b.Into b' i) (e : ι ↪ κ) : (b.reindex e).Into (b'.reindex e) i :=
  fun _ => congrArg (Prod.map e id) (h _)

lemma Into.support (h : b.Into b' i) : b.support ⊆ b'.support := by
  rintro _ ⟨a, rfl⟩
  exact ⟨_, h a⟩

lemma Into.eq (h : b.Into b' i) {j} (h' : b.Into b' j) : i = j :=
  b'.stack.emb_ext fun a => b'.site.injective ((h a).trans (h' a).symm)

lemma Into.free (h : b.Into b' i) : D.Free i :=
  b.stack.free b'.stack i fun a => congrArg (fun s => g.perm s.2) (h a)

lemma exists_into (h : b.support ⊆ b'.support) : ∃ i, b.Into b' i := by
  choose f hf using fun x => h ⟨x, rfl⟩
  have inj : Function.Injective f := fun x y e => b.site.injective (by rw [← hf, ← hf, e])
  obtain ⟨i, hi⟩ := b.stack.emb b'.stack ⟨f, inj⟩
    (fun x => congrArg (fun s => g.perm s.2) (hf x))
    (fun x => congrArg (fun s => (g.v s.2).2) (hf x))
  exact ⟨i, fun x => by rw [hi]; exact hf x⟩

end Book
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
