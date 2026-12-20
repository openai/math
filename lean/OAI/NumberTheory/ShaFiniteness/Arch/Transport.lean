module

public import OAI.NumberTheory.ShaFiniteness.Arch.Prism
public import OAI.NumberTheory.ShaFiniteness.Arch.Mesh

/-!
# Leakage bound from localization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.Canvas

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits NSA NumberField Stage Obj Paint

variable {D : Script} {S : Square D} {n : ℕ} {w : ℝ} {t : Tape S}
    (c : Canvas t n w) [t.Register] [IsTotallyComplex D.K]
    {ε : ℝ} {M : Paint D}

lemma rank_thin (h : Rate M 0) (k : Thin M ε) :
    len (c.bracket M).range ≤ ε := by
  obtain ⟨p,A,B,hp,ha,hb,rfl⟩ := factor h k
  rw [c.bracket_mul (ha.mul' (rate_mask D p)) hb, c.bracket_mul ha (rate_mask D p),
    c.bracket_mask]
  refine (Hom.len_mul_range_le_left ..).trans ((Hom.len_mul_range_le_right ..).trans ?_)
  rw [t.len_act_range (Op.rat_mask ..) (Op.pure_mask ..)]
  exact hp

lemma rank_dust (h : Rate M 0) (k : Dust M w ε) :
    len (c.bracket M).range ≤ ε := by
  obtain ⟨N,hn,hk⟩ := k
  have r : Rate N 0 := by simpa using h.sub (hk.mono (neg_nonpos.mpr c.wide.le))
  rw [sub_eq_zero.mp ((c.bracket_sub h r).symm.trans (c.bracket_tiny hk))]
  exact c.rank_thin r hn

variable {ι : Type} [Fintype ι] {b : D.S ⟶ᵢ fixed ι}
    {R : InfinitePlace D.K → ι → ι → Prop}

private def cellData (b : D.S ⟶ᵢ fixed ι) (M : Paint D)
    (v v' : InfinitePlace D.K) (i j : ι) :=
  spot v * wet D (Op.block b i) * M * (spot v' * wet D (Op.block b j))

private lemma mesh_cell (b : D.S ⟶ᵢ fixed ι) (h : Rate M 0) (v v' i j) :
    (c.mesh b).cell (c.bracket M) (v,i) (v',j) =
      c.bracket (cellData b M v v' i j) := by
  have hr (i) : Rate (wet D (Op.block b i)) 0 := rate_mask D _
  have ht (i) : c.bracket (wet D (Op.block b i)) = t.act (Op.block b i) := c.bracket_mask _
  rw [cellData, c.bracket_mul (((rate_spot v).mul' (hr i)).mul' h) ((rate_spot v').mul' (hr j)),
    c.bracket_mul ((rate_spot v).mul' (hr i)) h, c.bracket_mul (rate_spot v) (hr i),
    c.bracket_mul (rate_spot v') (hr j), ht, ht]
  rfl

omit [IsTotallyComplex D.K] [Fintype ι] in
private lemma cell_eq_zero (M : Paint D) {v v' : InfinitePlace D.K} {i j}
    (h : ¬(v = v' ∧ R v i j)) :
    cellData b (M - off b R M) v v' i j = 0 := by
  funext z
  by_cases h₁ : v = z
  · subst z
    by_cases h₂ : v' = v
    · subst v'
      simpa [cellData,spot] using hit_off (b := b)
        (show ¬R v i j from fun hr => h ⟨rfl,hr⟩) M
    · simp [cellData,spot,h₂]
  · simp [cellData,spot,h₁]

lemma gap_sharp (h : Rate M 0) (k : Sharp b R M w ε)
    {X Y : InfinitePlace D.K × ι → t.Cut}
    (hx : ∀ z, t.Cheap (X z)) (hs : ∀ z, t.Sp (X z))
    (hm : ∀ v i j, R v i j → X (v,j) ≤ Y (v,i)) :
    gap ((c.bracket M).map ((c.mesh b).blocks.glue X)) ((c.mesh b).blocks.glue Y) ≤ ε := by
  have h₁ := h.off b R
  have h₂ := h.sub h₁
  rw [show c.bracket M = _ from (sub_eq_iff_eq_add.mp (c.bracket_sub h h₁).symm)]
  refine (Hom.gap_add_map ..).trans ?_
  rw [gap_of_le ((c.mesh b).map_glue_le ?_),zero_add]
  · exact (gap_le_len ..).trans
      ((len_mono (Hom.map_le_range ..)).trans (c.rank_dust h₁ k))
  rintro ⟨v,i⟩ ⟨v',j⟩
  rw [c.mesh_cell b h₂]
  by_cases hr : v = v' ∧ R v i j
  · obtain ⟨rfl,hr⟩ := hr
    exact le_trans (c.stable_bracket (hx _) (hs _) _) (hm v i j hr)
  rw [cell_eq_zero _ hr,c.bracket_zero,Hom.zero_map]
  exact bot_le

end OAI.NumberTheory.ShaFiniteness.Arch.Canvas
