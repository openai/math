module

public import OAI.NumberTheory.Langlands.BenchLiberate
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Arrow costs and pullbacks on a bench

Given two passive arrows facing each other (`X → Y ← P`), after adding a
shared rank-one spectator one can find a commuting square (equation
checked in one observation) whose arrow into X misses at most as much as
the arrow into Y from P. See `Eye.pullback`. Note this is genuinely about
the *passive* category, at the expense of needing the spectator.

Also some basic lemmas on costs and on lifting columns with a support constraint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

open scoped Ac

namespace Eye

variable {B : Bench} {H : Heart} (e : B.Eye H)
variable {X Y Z P : B.N}

theorem cost_nonneg (f : B.Arr X Y) : 0 ≤ e.cost f :=
  div_nonneg ((len H.C).rk_nonneg _) e.scale_pos.le

theorem cost_le_src (f : B.Arr X Y) : e.cost f ≤ B.rank X := by
  rw [cost, div_le_iff₀' e.scale_pos, ← len_eval]
  exact (len H.C).rk_le_src _

theorem cost_le_tgt (f : B.Arr X Y) : e.cost f ≤ B.rank Y := by
  rw [cost, div_le_iff₀' e.scale_pos, ← len_eval]
  exact (len H.C).rk_le_tgt _

@[simp] theorem cost_aid (X : B.N) : e.cost (aid (B.F X)) = B.rank X := by
  rw [cost, map_aid, Length.rk_aid, len_eval, mul_div_cancel_left₀ _ e.scale_pos.ne']

@[simp] theorem cost_zero (X Y : B.N) : e.cost (0 : B.Arr X Y) = 0 := by simp [cost]

@[simp] theorem cost_neg (f : B.Arr X Y) : e.cost (-f) = e.cost f := by simp [cost]

theorem cost_add_le (f g : B.Arr X Y) : e.cost (f + g) ≤ e.cost f + e.cost g := by
  rw [cost, cost, cost, map_add, ← add_div]
  exact div_le_div_of_nonneg_right ((len H.C).rk_add_le ..) e.scale_pos.le

theorem cost_seq_le_left (f : B.Arr X Y) (g : B.Arr Y Z) : e.cost (f ≫ₐ g) ≤ e.cost f := by
  rw [cost, cost, map_seq]
  exact div_le_div_of_nonneg_right ((len H.C).rk_seq_le_left ..) e.scale_pos.le

theorem cost_seq_le_right (f : B.Arr X Y) (g : B.Arr Y Z) : e.cost (f ≫ₐ g) ≤ e.cost g := by
  rw [cost, cost, map_seq]
  exact div_le_div_of_nonneg_right ((len H.C).rk_seq_le_right ..) e.scale_pos.le

@[simp] theorem cost_wr (f : B.Arr X Y) (Z : B.N) :
    e.cost (B.A.wr f Z) = e.cost f * B.rank Z := by
  rw [cost, cost, map_wr, rk_wr, div_mul_eq_mul_div]

theorem cost_iso_seq {f : B.Arr X Y} (hf : f.IsIso) (g : B.Arr Y Z) :
    e.cost (f ≫ₐ g) = e.cost g := by
  rw [cost, cost, map_seq, Length.rk_epic_seq]
  exact (e.view.map_isIso hf).epic

theorem cost_seq_iso (f : B.Arr X Y) {g : B.Arr Y Z} (hg : g.IsIso) :
    e.cost (f ≫ₐ g) = e.cost f := by
  rw [cost, cost, map_seq, Length.rk_seq_monic]
  exact (e.view.map_isIso hg).monic

@[simp] theorem cost_wl (X : B.N) (f : B.Arr Y Z) :
    e.cost (B.A.wl X f) = e.cost f * B.rank X := by
  rw [Active.wl, cost_iso_seq, cost_seq_iso, cost_wr]
  · exact B.F.map_isIso (IsoA.inv_isIso _)
  · exact B.F.map_isIso (IsoA.hom_isIso _)

@[simp] theorem cost_openR (u : IsoA (B.F (tUnit B.N)) (B.F P)) (f : B.Arr X Y) :
    e.cost (B.A.openR u f) = e.cost f := by
  rw [Active.openR, cost_iso_seq (hf := IsoA.inv_isIso _), cost_seq_iso (hg := IsoA.hom_isIso _)]

@[simp] theorem cost_move (m : B.S.Move) (f : B.Arr X Y) :
    e.cost (B.s.move m f) = e.cost f := by
  obtain ⟨r, hr, hf⟩ := B.s.exists_tiny f
  obtain ⟨j, _, -, -, hj, hj'⟩ := B.S.extend m hr
  obtain ⟨u, -, hu⟩ := B.s.inner (hr.sup (hr.act m)) hj'
  have h := congrArg e.cost (hu f)
  rw [cost_seq_iso, cost_iso_seq, cost_wr, cost_wr, B.rank_unit, mul_one, mul_one] at h
  · simpa only [hf hj] using h.symm
  · exact (B.A.wlIso _ u).hom_isIso
  · exact (B.A.wlIso _ u).hom_isIso

variable {e}

/-- Lift inside a bank. -/
theorem Rich.onto_bank (he : e.Rich) {f : Mor (e.eval X) (e.eval Y)}
    {b : B.S.Region} (hb : B.S.Bank b) (hf : e.store.Supports b f) :
    ∃ g : B.Arr X Y, e.map g = f ∧ B.s.Supports b g := by
  obtain ⟨r, hr, hrb, hs⟩ := hf.shrink
  obtain ⟨m, hm, hm', -⟩ := hb.fresh hr
  obtain ⟨g, hg⟩ := he.onto f
  refine ⟨B.s.move m g, ?_, (B.s.supports_move ..).mono (hm'.trans (sup_le hrb le_rfl))⟩
  rw [e.map_move, hg, hs.fix hm]

/-- Choose a column generating a subobject after one specified projection. -/
theorem Rich.columns_proj (he : e.Rich) (S : Sb (e.eval X)) (f : Mor (e.eval X) (e.eval Y)) :
    ∃ g : B.Arr Y X, (e.map g).range ≤ S ∧ (e.map g ≫ₐ f).range = f.push S := by
  obtain ⟨a, ha⟩ := he.columns S (S.incl ≫ₐ f)
  obtain ⟨g, hg⟩ := he.onto (a ≫ₐ S.incl)
  refine ⟨g, ?_, ?_⟩
  · rw [hg, Mor.range_seq]
    exact (S.incl.push_le_range _).trans_eq S.range_incl
  · rw [hg, Mor.seq_assoc, ha, Mor.range_seq, S.range_incl]

theorem Rich.range (he : e.Rich) (S : Sb (e.eval X)) :
    ∃ g : B.Arr X X, (e.map g).range = S := by
  obtain ⟨g, -, hg⟩ := he.columns_proj S (aid _)
  exact ⟨g, by simpa using hg⟩

/-- Fit a relation exactly on its first projection. -/
theorem Rich.pull_range (he : e.Rich)
    (f : Mor (e.eval X) (e.eval Y)) (p : Mor (e.eval P) (e.eval Y)) :
    ∃ (q : B.Arr X X) (t : B.Arr X P),
      (e.map q).range = f.pull p.range ∧ e.map q ≫ₐ f = e.map t ≫ₐ p := by
  let a : Mor (e.eval (bip X P)) _ := e.eval.map bip.fst
  let b : Mor (e.eval (bip X P)) _ := e.eval.map bip.snd
  let S := ((a ≫ₐ f) - (b ≫ₐ p)).ker
  have hS : ∀ x, x ∈ S ↔ f (a x) = p (b x) := by simp [S, sub_eq_zero]
  obtain ⟨g, hg, hg'⟩ := he.columns_proj S a
  refine ⟨g ≫ₐ B.F.map bip.fst, g ≫ₐ B.F.map bip.snd, ?_, ?_⟩
  · rw [map_seq, map_passive, hg']
    ext y
    rw [Mor.mem_push, Mor.mem_pull, Mor.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ((hS x).mp hx).symm⟩
    · rintro ⟨z, hz⟩
      let x : El (e.eval (bip X P)) :=
        (e.eval.map bip.inl) y + (e.eval.map bip.inr) z
      have hx : a x = y := by simp [x, a, ← Mor.seq_apply, ← AF.map_seq]
      have hx' : b x = z := by simp [x, b, ← Mor.seq_apply, ← AF.map_seq]
      exact ⟨x, by rw [hS, hx, hx', hz], hx⟩
  · rw [map_seq, map_passive, map_seq, map_passive]
    apply Mor.ext
    intro x
    simp only [Mor.seq_apply]
    exact (hS _).mp (hg ⟨x,rfl⟩)

theorem Rich.pullback_active (he : e.Rich) (f : B.Arr X Y) (p : B.Arr P Y) :
    ∃ (q : B.Arr X X) (t : B.Arr X P),
      B.rank X - e.cost q ≤ B.rank Y - e.cost p ∧ e.map q ≫ₐ e.map f = e.map t ≫ₐ e.map p := by
  obtain ⟨q, t, hq, h⟩ := he.pull_range (e.map f) (e.map p)
  refine ⟨q, t, ?_, h⟩
  have hd (X : B.N) : B.rank X = len H.C (e.eval X) / e.scale := by
    rw [len_eval, mul_div_cancel_left₀ _ e.scale_pos.ne']
  rw [hd X, hd Y, cost, cost, ← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ e.scale_pos.le
  rw [Length.rk, Length.rk, hq]
  have h1 := (len H.C).ker_add_rk (e.map f ≫ₐ (e.map p).range.proj)
  rw [Mor.ker_seq, Sb.ker_proj] at h1
  linarith only [h1, (len H.C).sb_add_quot (e.map p).range,
    (len H.C).rk_le_tgt (e.map f ≫ₐ (e.map p).range.proj)]

/-- Pullback with a spectator. -/
theorem pullback (he : e.Rich) (hB : B.HasSpread) (f : Mor X Y) (p : Mor P Y) :
    ∃ (E : B.N) (q : Mor (X ⊗ₒ E) (X ⊗ₒ E)) (t : Mor (X ⊗ₒ E) (P ⊗ₒ E)),
      B.rank E = 1 ∧ B.rank X - e.cost (B.F.map q) ≤ B.rank Y - e.cost (B.F.map p) ∧
      e.eval.map (q ≫ₐ f ▷ₐ E) = e.eval.map (t ≫ₐ p ▷ₐ E) := by
  obtain ⟨q, t, hc, h⟩ := he.pullback_active (B.F.map f) (B.F.map p)
  obtain ⟨E, u, hE, -, ⟨q', hq⟩, ⟨t', ht⟩⟩ :=
    hB.two B.S.bank_top (B.s.supports_top q) (B.s.supports_top t)
  refine ⟨E, q', t', hE, by rwa [hq, cost_openR], ?_⟩
  simp only [← map_passive, AF.map_seq, hq, ht, ← B.A.openR_passive u,
    ← Active.openR_seq, map_openR, map_seq, h]

theorem Rich.factor (he : e.Rich)
    (f : Mor (e.eval X) (e.eval Y)) (p : Mor (e.eval P) (e.eval Y))
    (h : f.range ≤ p.range) :
    ∃ t : B.Arr X P, e.map t ≫ₐ p = f := by
  obtain ⟨q, t, hq, ht⟩ := he.pull_range f p
  have hq' : (e.map q).range = ⊤ := by
    rw [hq]
    exact top_unique (fun x _ => h ⟨x,rfl⟩)
  have hi : (e.map q).IsIso := by
    rw [(len_faithful _).isIso_iff, Length.rk, hq']
    simp
  obtain ⟨v, -, hv⟩ := hi
  obtain ⟨t', ht'⟩ := he.onto (v ≫ₐ e.map t)
  exact ⟨t', by rw [ht', Mor.seq_assoc, ← ht, ← Mor.seq_assoc, hv, Mor.aid_seq]⟩

theorem factor (he : e.Rich) (hB : B.HasSpread) (f : Mor X Y) (p : Mor P Y)
    (h : (e.eval.map f).range ≤ (e.eval.map p).range) :
    ∃ (E : B.N) (t : Mor (X ⊗ₒ E) (P ⊗ₒ E)),
      B.rank E = 1 ∧ e.eval.map (t ≫ₐ p ▷ₐ E) = e.eval.map (f ▷ₐ E) := by
  obtain ⟨t, ht⟩ := he.factor (e.map (B.F.map f)) (e.map (B.F.map p)) h
  obtain ⟨_, u, hE, -, t', h⟩ := hB.one B.S.bank_top (B.s.supports_top t)
  refine ⟨_,t',hE,?_⟩
  simp only [← map_passive, AF.map_seq, h, ← B.A.openR_passive u,
    ← Active.openR_seq, map_openR, map_seq, ht]

end Eye
end OAI.NumberTheory.Langlands.LatticeModifications.Bench
