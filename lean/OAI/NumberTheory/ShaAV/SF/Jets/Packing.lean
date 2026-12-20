module

public import OAI.NumberTheory.ShaAV.SF.Jets.Replicate
public import OAI.NumberTheory.ShaAV.SF.Jets.Table

/-!
# Choosing near-full replication

For each raw family we choose a replication into the standard pad,
respecting the weight constraint when necessary and leaving as few
spare slots as possible. The fitting hypothesis thus supplies padding
of density tending to zero; its contribution to rank later vanishes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Filter Classical

variable {u : ParamV}

lemma resize_best (s s' : Shape) (fek : Prop) :
    ∃ t : Resize s s' fek, ∀ ε, (∃ w : Resize s s' fek, w.toTile.Dense ε) →
      t.toTile.Dense ε := by
  have : Nonempty (Resize s s' fek) :=
    ⟨⟨⟨0,Function.Embedding.ofIsEmpty⟩,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩⟩
  let spare (t : Resize s s' fek) := Nat.card t.Spare
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := wellFounded_lt.has_min (Set.range spare) (Set.range_nonempty _)
  use t
  rintro ε ⟨w,hw⟩
  apply LE.le.trans hw
  have hm : Nat.card t.Spare ≤ Nat.card w.Spare :=
    le_of_not_gt (ht (spare w) ⟨w,rfl⟩)
  have ht := t.card
  have hw := w.card
  exact_mod_cast show w.n * Fintype.card s.I ≤ t.n * Fintype.card s.I by omega

lemma FitsPad.resize {s : Shape} {j : ℕ} {fek : Prop} {ε : ℝ}
    (h : FitsPad u.dim j s.wt s.edge fek ε) :
    ∃ w : Resize s (board u j) fek, w.toTile.Dense ε := by
  obtain ⟨n,hn,f,h⟩ := h
  refine ⟨⟨⟨n,(Equiv.prodComm ..).toEmbedding.trans f⟩,?_,?_⟩,hn⟩
  · intro hf l x y m hm hw
    simp only [board]
    exact_mod_cast (h hf).1 l x y m hm hw
  · intro hf l x m hw
    simp only [board]
    exact_mod_cast (h hf).2 l x m hw

variable {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ} [NeZero d] {D : Domain A d}

lemma Correct.table {s : ℕ → Shape} {P : ∀ j, Pack D (s j)} (h : Correct P) :
    Nonempty (Table A d) := by
  choose t ht using fun j => resize_best (s j) (board u j) (d = u.dF)
  have dense (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, (t j).toTile.Dense ε :=
    (h.fit ε hε).mono fun j hj => ht j ε hj.resize
  refine ⟨⟨D,(fun j => (P j).resize (t j)),h.toSolid.resize t,?_,?_⟩⟩
  · have pos : ∀ᶠ j in atTop, 0 < (t j).n := by
      filter_upwards [dense (1 / 2) (by norm_num),eventually_gt_atTop 0] with j hj hj0
      have : NeZero j := ⟨hj0.ne'⟩
      exact_mod_cast pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hj)
        (Nat.cast_nonneg _)
    have hL := u.L_pos
    have hP := u.P_pos
    filter_upwards [pos,h.loc,dense (1 / 2 / u.L^30) (by positivity),
      dense (1 / 2 / u.P ^ (160 * Param.A)) (by positivity)] with j hj hl ht hf
    exact hl.resize (t j) hj ht hf
  · intro hd ε hε
    filter_upwards [dense ε hε,h.perm hd] with j hj hp
    let r := (t j).slot u d
    refine ⟨(Finset.univ (α := r.Spare)).map (Function.Embedding.subtype _),?_,fun v x y hy hne => ?_⟩
    · rw [Finset.card_map,Finset.card_univ,← Nat.card_eq_fintype_card]
      exact r.spare_le (hj.pre _)
    change r.pad _ 1 x y ≠ 0 at hne
    rcases r.entry x y with ⟨l,x,y,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
    · rw [Tile.pad_put] at hne
      exact hp v x y hne
    · exact (hy (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩)).elim
    · exact (hne (hf.pad ..)).elim

theorem Theory.directory (h : Theory A) : Nonempty (Directory A) := by
  refine ⟨fun d _ hd => Classical.choice ?_⟩
  obtain ⟨D,s,P,hP⟩ := h d hd
  exact hP.table

end OAI.NumberTheory.ShaFiniteness.Jets.Raw
