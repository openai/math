module

public import OAI.NumberTheory.ShaAV.SF.Jets.Tiling
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI

/-!
# Replication of finite packets

Transport finite-stage properties along index embeddings, by making
copies and padding with the identity. Overlap needs weight compatibility,
and the low-rank error in localization can increase in proportion to
the number of spare indices. There is **no** increase in the rank cost
of ordinary steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open OAI.NumberTheory.RankCircuits EC Classical

variable {I J : Type} {u : ParamV} {K : Amb} {d j : ℕ}

section
variable [DecidableEq J] (t : Tile I J)

lemma Based.pad {M : Matrix I I ℂ} (h : Based K M) : Based K (t.pad M 1) := by
  intro x y
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
  · rw [Tile.pad_put]
    exact h ..
  · simp
  · simp [hf.pad]

lemma Cost.pad {c} {M : Matrix I I ℂ} (h : Cost M c) : Cost (t.pad M 1) c := by
  obtain ⟨f,hf,h0,hc,h⟩ := h
  refine ⟨f,hf,h0,hc,fun w x y => ?_⟩
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
  · rw [Tile.pad_put]
    exact h ..
  · simp [h0]
  · simp [hp.pad,Real.exp_nonneg]

section
variable {M : Matrix I I (PowerSeries ℂ)} {c : ℝ}

private lemma coeff_pad {w : World} {n : ℕ} (hc : 0 ≤ c)
    (h : ∀ x y, w.v (PowerSeries.coeff n (M x y)) ≤ Real.exp c) (x y) :
    w.v (PowerSeries.coeff n (t.pad M 1 x y)) ≤ Real.exp c := by
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
  · rw [Tile.pad_put]
    exact h ..
  · rw [Tile.pad_spare,Pi.one_apply,PowerSeries.coeff_one]
    split
    · simp only [map_one,Real.one_le_exp_iff]
      exact hc
    · simp [Real.exp_nonneg]
  · simp [hp.pad,Real.exp_nonneg]

lemma SeriesCost.pad (h : SeriesCost j M c) : SeriesCost j (t.pad M 1) c := by
  obtain ⟨f,hf,h0,hc,h⟩ := h
  exact ⟨f,hf,h0,hc,fun w x y n =>
    coeff_pad t (mul_nonneg (by positivity) (h0 w)) (fun _ _ => h ..) x y⟩

lemma SlopedCost.pad {slope} (h : SlopedCost j slope M c) :
    SlopedCost j slope (t.pad M 1) c := by
  obtain ⟨hs,hs0,f,hf,h0,hc,h⟩ := h
  refine ⟨hs,hs0,f,hf,h0,hc,fun w x y n => coeff_pad t ?_ (fun _ _ => h ..) x y⟩
  exact add_nonneg (mul_nonneg (by positivity) (h0 w)) (mul_nonneg (by positivity) (hs0 w))

end

variable {q : Nat.Primes} {e : ℂ ≃+* Cp q}

lemma Records.pad {N : Type} {Y : N → Polynomial ℂ}
    {M : N → Matrix I I (PowerSeries ℂ)} (h : Records K e Y M) :
    Records K e Y (fun i => t.pad (M i) 1) := by
  intro k x y
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
  · simp only [Tile.pad_put]
    exact h ..
  · exact ⟨1,one_mem _,by simp⟩
  · exact ⟨0,zero_mem _,by simp [hp.pad]⟩

variable [DecidableEq I] [Fintype I] [Fintype J]

lemma LocalGL.pad {M : Matrix I I ℂ} (h : LocalGL e M) :
    LocalGL e (t.pad M 1) := by
  refine ⟨fun x y => ?_,by simp [Tile.det_pad,h.det]⟩
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
  · rw [Tile.pad_put]
    exact h.entry ..
  · simp
  · simp [hp.pad]

lemma Tile.press (M : Matrix I I (PowerSeries ℂ)) (k : ℕ) :
    Jet.press k (t.pad M 1) = (t.post (Fin k)).pad (Jet.press k M) 1 := by
  refine Matrix.ext ?_
  rintro ⟨x,a⟩ ⟨y,b⟩
  rw [Jet.press_coeff]
  dsimp only
  rcases t.entry x y with ⟨s,r,c,rfl,rfl⟩ | ⟨z,rfl,rfl⟩ | hp
  · rw [pad_put]
    exact (((t.post _).pad_put _ _ s (r,a) (c,b)).trans (Jet.press_coeff k M _ _)).symm
  · rw [pad_spare,Pi.one_apply,PowerSeries.coeff_one,pad_post_spare]
    split_ifs <;> first | rfl | omega
  · rw [hp.pad,(hp.post a b).pad]
    simp

end

section
variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K}
    [DecidableEq J] [Fintype I] [Fintype J]

lemma Localized.pad {M : Matrix I I ℂ}
    {r : I → ℕ} {r' : J → ℕ} {p : I → u.Grid d} {p' : J → u.Grid d}
    {v ε τ R} (h : Localized A j r p v ε τ R M) (t : Tile I J)
    (hr : ∀ s x, r' (t.put s x) = r x) (hp : ∀ s x, p' (t.put s x) = p x)
    (hn : 0 < t.n) (hε : 0 ≤ ε) (hd : t.Dense ε) :
    Localized A j r' p' v (ε + ε) τ R (t.pad M 1) := by
  intro w
  obtain ⟨e,he,h⟩ := h w
  refine ⟨e,he,fun a ha hb => ?_⟩
  obtain ⟨src,dst,h0,hs,ht,F,hF,h⟩ := h a ha (fun x y => by
    simpa only [Tile.pad_put,hr] using hb (t.put ⟨0,hn⟩ x) (t.put ⟨0,hn⟩ y))
  let g (x : t.Spare) := if dst (p' x) = src (p' x) then 0 else (1 : ℂ)
  refine ⟨src,dst,h0,hs,ht,t.pad F g,t.rank_ratio hF hε hd g,fun x y => ?_⟩
  rcases t.entry x y with ⟨s,i,j,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
  · simpa [hr,hp] using h i j
  · simp [g,Real.exp_nonneg]
  · simp [hf.pad,Real.exp_nonneg]

end

variable {s s' : Shape}

/-- A replication on shapes, optionally required to preserve the
weight and overflow constraints. -/
structure Resize (s s' : Shape) (fek : Prop) extends Tile s.I s'.I where
  weight : fek → ∀ l x y (m : ℕ), 0 < m → s.wt y ≤ s.wt x + m →
    s'.wt (toTile.put l y) ≤ s'.wt (toTile.put l x) + m
  edge : fek → ∀ l x (m : ℕ), s.edge ≤ s.wt x + m →
    s'.edge ≤ s'.wt (toTile.put l x) + m

variable {fek : Prop} (t : Resize s s' fek)

def Resize.slot (u : ParamV) (d : ℕ) : Tile (Slot u d s.I) (Slot u d s'.I) :=
  t.toTile.pre _

def Resize.spur (u : ParamV) (d k : ℕ) : Tile (Spur u d s.I k) (Spur u d s'.I k) :=
  (t.slot u d).post _

variable [NeZero d]

lemma Margin.pad {k : ℕ} {M : Matrix (Spur u d s.I k) (Spur u d s.I k) ℂ} {b}
    (h : Margin K M b) : Margin K ((t.spur u d k).pad M 1) b := by
  refine ⟨h.based.pad _,h.cost.pad _,Tile.unit_pad _ h.unit,fun x y ne => ?_⟩
  rcases (t.spur u d k).entry x y with ⟨l,r,c,rfl,rfl⟩ | ⟨z,rfl,rfl⟩ | hf
  · rw [Tile.pad_put] at ne
    exact h.edge _ _ ne
  · exact ⟨rfl,le_rfl⟩
  · exact (ne (hf.pad ..)).elim

variable [NumberField K] [IsGalois ℚ K] {A : ArenaV u K} {D : Domain A d}

def Pack.resize (P : Pack D s) : Pack D s' where
  eval z a := (t.slot u d).pad (P.eval z a) 1
  center z := (t.slot u d).pad (P.center z) 1

variable {P : Pack D s}

lemma Pack.forward_resize (z a k) :
    (P.resize t).forward z a k = (t.spur u d k).pad (P.forward z a k) 1 :=
  (t.slot u d).press _ _

lemma Static.resize (h : Static j P) : Static j (P.resize t) where
  based z hz a x y n := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
    · rw [Tile.pad_put]
      exact h.based z hz ..
    · rw [Tile.pad_spare,Pi.one_apply,PowerSeries.coeff_one]
      split <;> simp
    · simp [hf.pad]
  center z hz a x y := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
    · simp [h.center z hz]
    · simp
    · simp [hf.pad]
  still z hz x y := by
    simp only [Pack.resize]
    rcases (t.slot u d).entry x y with ⟨l,r,c,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hf
    · simp [h.still z hz]
    · simp
    · simp [hf.pad]
  identity := by simp only [Pack.resize,h.identity,Tile.pad_one]
  gl z hz q hq e := (h.gl z hz q hq e).pad _
  price S i hi σ := (h.price S i hi σ).pad _

lemma TestLoc.resize (h : TestLoc j P (1 / 2)) (hn : 0 < t.n)
    (ht : t.toTile.Dense (1 / 2 / u.L^30))
    (hf : t.toTile.Dense (1 / 2 / u.P ^ (160 * Param.A))) :
    TestLoc j (P.resize t) 1 where
  tor hd v := by
    have hL := u.L_pos
    simp only [Pack.resize]
    convert (h.tor hd v).pad (p' := Prod.fst) (r' := fun _ => 0)
      (t.slot u d) (fun _ _ => rfl) (fun _ _ => rfl) hn (by positivity) (ht.pre _) using 1
    ring
  formal hd e k hk := by
    have hP := u.P_pos
    rw [Pack.forward_resize]
    convert (h.formal hd e k hk).pad (p' := fun x => x.1.1) (r' := fun x => x.2.val)
      (t.spur u d k) (fun _ _ => rfl) (fun _ _ => rfl) hn
      (by positivity) ((hf.pre _).post _) using 1
    ring

lemma Step.resize {z a b e c} (h : Step P z a b e j c) :
    Step (P.resize t) z a b e j c := by
  intro k
  obtain ⟨L,R,hL,hR,h⟩ := h k
  refine ⟨_,_,hL.pad t,hR.pad t,?_⟩
  simp only [Pack.forward_resize,← Tile.pad_mul,← Tile.pad_sub,mul_one,sub_self]
  have hP := u.P_pos
  exact Tile.rank_ratio_zero _ h (by positivity)

lemma Overlap.resize {z a c} (h : Overlap P z a j c) (hf : fek) :
    Overlap (P.resize t) z a j c := by
  intro k
  obtain ⟨M,hb,hc,hwt,h⟩ := h k
  refine ⟨(t.spur u d k).pad M 1,hb.pad _,hc.pad _,fun x y ne => ?_,?_⟩
  · rcases (t.spur u d k).entry x y with ⟨l,x,y,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
    · rw [Tile.pad_put] at ne
      rcases hwt x y ne with rfl | ⟨he,hlt,hwt⟩
      · exact .inl rfl
      refine .inr ⟨he,hlt,?_⟩
      change s'.wt (t.put l y.1.2) + (x.2.val : ℝ) ≤ s'.wt (t.put l x.1.2) + y.2.val
      have he := t.weight hf l x.1.2 y.1.2 (y.2.val - x.2.val) (Nat.sub_pos_of_lt hlt)
      rw [Nat.cast_sub hlt.le] at he
      linarith only [he (by linarith only [hwt])]
    · exact .inl rfl
    · exact (ne (hp.pad ..)).elim
  · simp only [Pack.forward_resize,← Tile.pad_mul,← Tile.pad_sub,mul_one,sub_self]
    intro x y ne
    rcases (t.spur u d k).entry x y with ⟨l,x,y,rfl,rfl⟩ | ⟨b,rfl,rfl⟩ | hp
    · rw [Tile.pad_put] at ne
      obtain ⟨hle,hwt⟩ := h x y ne
      refine ⟨hle,?_⟩
      change s'.edge + (x.2.val : ℝ) ≤ s'.wt (t.put l x.1.2) + y.2.val
      have he := t.edge hf l x.1.2 (y.2.val - x.2.val)
      rw [Nat.cast_sub hle] at he
      linarith only [he (by linarith only [hwt])]
    · simp at ne
    · exact (ne (hp.pad ..)).elim

lemma Solid.resize {s s' : ℕ → Shape} {P : ∀ j, Pack D (s j)} (h : Solid P)
    (t : ∀ j, Resize (s j) (s' j) (d = u.dF)) :
    Solid (fun j => (P j).resize (t j)) where
  static := h.static.mono fun j hj => hj.resize (t j)
  tor hd := (h.tor hd).mono fun j hj v => (hj v).pad ((t j).slot u d)
  formal hd := (h.formal hd).imp fun _ hs =>
    hs.mono fun j hj e => (hj e).pad ((t j).slot u d)
  growth z hz a :=
    (h.growth z hz a).imp fun _ hc => hc.mono fun j hj => hj.pad ((t j).slot u d)
  walk hd z hz a := by
    obtain ⟨b,b0,bn,h⟩ := h.walk hd z hz a
    refine ⟨b,b0,bn,fun i hi => ?_⟩
    rcases h i hi with h|⟨e,c,h⟩
    · exact .inl h
    · exact .inr ⟨e,c,h.mono fun j hj => hj.resize (t j)⟩
  overlap hd z hz a :=
    (h.overlap hd z hz a).imp fun _ hc => hc.mono fun j hj => hj.resize (t j) hd
  ram S i hi q hq w τ := by
    obtain ⟨e,he,a,hs,h⟩ := h.ram S i hi q hq w τ
    exact ⟨e,he,a,hs,h.mono fun j hj => hj.pad ((t j).slot u d)⟩
  meet S i hi w σ v hv := by
    obtain ⟨e,he,a,b,h⟩ := h.meet S i hi w σ v hv
    refine ⟨e,he,a,b,h.mono fun j hj => ?_⟩
    convert hj.pad ((t j).slot u d) using 1
    funext x
    cases x <;> rfl

end OAI.NumberTheory.ShaFiniteness.Jets.Raw
