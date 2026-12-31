module

public import OAI.NumberTheory.Langlands.Separation.SkyDress.Target
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Exact Gaussian flags: array-limit to literal tensor slots
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.SkyDress

open Filter hiding map_top map_bot map_inf map_sup
open FlagSky

universe u


section
variable {I : Type} [Weather I] {A : I → Stage} {X : Obj A} {R : Type*}
  [Lattice R] [BoundedOrder R] [Ranked R]
  (f : RankLimit (skyU I) X.sb X.mult R)

def through (s : X.Lat) : R := f (X.surj s).choose

theorem through_lim (a) : through f (X.lim a) = f a :=
  f.eq_iff.mpr (X.lim.eq_iff.mp (X.surj _).choose_spec)

def throughHom : RankHom X.Lat R where
  toFun := through f
  map_sup' a b := by
    obtain ⟨a,rfl⟩ := X.surj a
    obtain ⟨b,rfl⟩ := X.surj b
    rw [← map_sup, through_lim, map_sup, through_lim, through_lim]
  map_inf' a b := by
    obtain ⟨a,rfl⟩ := X.surj a
    obtain ⟨b,rfl⟩ := X.surj b
    rw [← map_inf, through_lim, map_inf, through_lim, through_lim]
  map_top' := by
    show through f ⊤ = _
    rw [← map_top X.lim, through_lim, map_top]
  map_bot' := by
    show through f ⊥ = _
    rw [← map_bot X.lim, through_lim, map_bot]
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' a := by
    obtain ⟨a,rfl⟩ := X.surj a
    rw [one_mul, through_lim]
    exact tendsto_nhds_unique (f.tendsto_rk _) (X.lim.tendsto_rk _)
end

section
open ArrayLens

theorem peel_eq (L n : ℕ) :
    places Fin.castSuccEmb = split (peel L n) := by
  apply ArrayLens.ext
  intro w x
  rw [put_split]
  unfold places
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [slots_out, peel_last]
    · rfl
    · rintro ⟨i,h⟩; exact Fin.castSucc_ne_last i h
  | cast i =>
    rw [peel_castSucc]
    exact slots_put ..

variable {I : Type} [Weather I] {A : I → Stage} (X : Obj A) {n : ℕ}

theorem tile_succ (i : I) (S : Sb (copies (Words (A i).L n) (X.E i))) :
    (slotArrow X (@Fin.castSuccEmb n)).hom i S = Sb.tile S (peel _ n) := by
  change Sb.tile S (places (@Fin.castSuccEmb n)).cut = _
  rw [peel_eq]
  have h := congrArg (fun F => Score.ge F 1)
    (flag_split (Score.ind S) (peel _ n))
  simpa [flag, Score.ge_ind, not_le.mpr zero_lt_one] using h

theorem tile_turn (t : Turn n) (i : I) (S : Sb (copies (Words (A i).L n) (X.E i))) :
    (slotArrow X t.perm.toEmbedding).hom i S = S.reindex (t.word _) := by
  change S.tile (places t.perm.toEmbedding).cut = _
  rw [places, slots_equiv, ← Turn.word]
  have h := congrArg (fun F => Score.ge F 1)
    (flag_ofEquiv (Score.ind S) (t.word _))
  simpa [flag, Score.ge_ind, not_le.mpr zero_lt_one] using h

end

namespace Point

variable {A : ℕ → Stage.{u}} {V : UFrame ℕ} {Z : ∀ k, Beam (A k)}
variable (p : Point A V Z)

def aux : Obj (A ∘ p.j) := ⟨p.E, Eventually.of_forall fun i => (p.unit i).symm ▸ zero_lt_one⟩

variable [Serre.Available.{u}] [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C]

variable (n : ℕ)

def zipAt (i : p.I) : RankHom ((p.aux.slot n).sb i) (Sb ((p.rack n).rep i)) :=
  dressHom _ (Z (p.j i)).Y (p.E i) n

theorem zip_scale (i : p.I) :
    (p.zipAt n i).scale = (p.aux.slot n).mult i := by
  let f := p.zipAt n i
  have h := f.rk_apply ⊤
  rw [map_top] at h
  have e : rk (⊤ : Sb ((p.rack n).rep i)) = 1 := by
    simp
    exact p.len_at n i
  rw [e] at h
  exact eq_inv_of_mul_eq_one_left h.symm

def zipper : BoundedLatticeHom (∀ i, (p.aux.slot n).sb i)
    (∀ i, Sb ((p.rack n).rep i)) where
  toFun s i := p.zipAt n i (s i)
  map_sup' _ _ := funext fun _ => map_sup _ _ _
  map_inf' _ _ := funext fun _ => map_inf _ _ _
  map_top' := funext fun _ => map_top _
  map_bot' := funext fun _ => map_bot _

def zipLim : RankLimit (skyU p.I) (p.aux.slot n).sb (p.aux.slot n).mult (Sb (p.rack n)) where
  toBoundedLatticeHom := (p.plan.subHom _).comp (p.zipper n)
  nonneg := Eventually.of_forall (p.aux.slot n).mult_nonneg
  tendsto_rk' x :=
    (((skyU p.I).ranked_transfers p.C).sb (p.rack n) (p.zipper n x)).congr fun i => by
      change rk (p.zipAt n i (x i)) = _
      rw [RankHom.rk_apply, zip_scale]

def zip : RankHom (p.aux.slot n).Lat (Sb (p.rack n)) := throughHom (p.zipLim n)

@[simp] theorem scale_zip : (p.zip n).scale = 1 := rfl

theorem zip_lim (x) :
    p.zip n ((p.aux.slot n).lim x) =
      p.plan.sub _ (fun i => dress (Z (p.j i)).Y (x i)) :=
  through_lim (p.zipLim n) x

variable {n}

theorem zip_succ (s : (p.aux.slot n).Lat) :
    p.Appends (p.zip n s)
      (p.zip _ ((slotArrow _ Fin.castSuccEmb).lift s)) := by
  obtain ⟨x,rfl⟩ := (p.aux.slot n).surj s
  rw [Arrow.lift_lim, zip_lim, zip_lim]
  refine ⟨_, rfl, congrArg (p.plan.sub _) (funext fun i => ?_)⟩
  exact ((congrArg (dress (Z (p.j i)).Y) (tile_succ p.aux i (x i))).trans (dress_tile ..)).symm

theorem zip_turn (s : (p.aux.slot n).Lat) (t : Turn n) :
    p.zip n ((slotArrow _ t.perm.toEmbedding).lift s) =
      (p.braid t).hom.push (p.zip n s) := by
  obtain ⟨x,rfl⟩ := (p.aux.slot n).surj s
  rw [Arrow.lift_lim, zip_lim, zip_lim]
  refine Eq.trans (congrArg (p.plan.sub _) (funext fun i => ?_))
    (p.plan.sub_push (p.rack n) (p.rack n) (fun i => (t.braid (Z (p.j i)).W (p.E i)).hom) _)
  exact (congrArg (dress (Z (p.j i)).Y) (tile_turn p.aux t i (x i))).trans (dress_turn ..)

theorem zip_gate (s : (p.aux.slot n).Lat) (g : ∀ k, Gate (A k).L n) :
    p.zip n ((gateArrow p.aux (fun i => g (p.j i))).lift s) =
      (p.gate g).hom.push (p.zip n s) := by
  obtain ⟨x,rfl⟩ := (p.aux.slot n).surj s
  rw [Arrow.lift_lim, zip_lim, zip_lim]
  refine Eq.trans (congrArg (p.plan.sub _) (funext fun i => ?_))
    (p.plan.sub_push (p.rack n) (p.rack n)
      (fun i => (SkyDress.gate (Z (p.j i)).Y (p.E i) (g (p.j i))).hom) _)
  exact dress_gate (Z (p.j i)).Y (x i) (g (p.j i))

theorem of_pure (X : ∀ n, Flag p.aux n) (h : Pure A V p.j p.aux X) : Found A V Z := by
  refine ⟨p, fun e => (p.zip _).mapScore (up e (X _)), ?_⟩
  constructor
  · exact fun {n k} e => (l2_up e (h.lp n)).mapScore _
  · intros
    simp [h.law]
  · intro n g x
    have hr : up (.refl _) (X n) = X n :=
      (act_shuffles (.refl _) (h.lp n)).symm.trans
        (h.fixed (fun k => shuffles (A k).L n (.refl _)))
    dsimp only
    rw [hr, RankHom.ge_mapScore, ← zip_gate]
    have H := congrArg (fun F => p.zip n (Score.ge F x)) (h.fixed g)
    rw [act, RankHom.ge_mapScore] at H
    exact H
  · intro n k q e
    dsimp only
    rw [h.reorder]
  · intro n k e t x
    dsimp only
    rw [← up_trans _ _ (h.lp n), up.eq_def (F := up e (X n))]
    simp only [RankHom.ge_mapScore]
    exact p.zip_turn ((up e (X n)).ge x) t
  · intro n k e x
    dsimp only
    rw [← up_trans _ _ (h.lp n), up.eq_def (F := up e (X n))]
    simp only [RankHom.ge_mapScore]
    exact p.zip_succ ((up e (X n)).ge x)
  · intro n m k e
    dsimp only
    obtain ⟨h₁,h₂⟩ := h.disjoint _ _ _ e
    constructor
    · rw [← RankHom.mapScore_add, h₁]
    · simp [h₂]

end Point

variable (A : ℕ → Stage.{u}) (V : UFrame ℕ) (Z : ∀ k, Beam (A k))
  [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C]

public theorem found [Serre.Available.{u}]
    (h : PureExists A V) : Found A V Z := by
  obtain ⟨I,w,j,S,X,hX⟩ := h
  let p : Point A V Z := { I := I, j := j, E := S.E, unit := hX.unit }
  exact p.of_pure X hX

public theorem rescalings [∀ k, AllLengths (A k).C] : Rescalings A := by
  intro k r hr
  obtain ⟨Y,e⟩ := AllLengths.exists_len (C := (A k).C) r hr.le
  exact ⟨tRight Y, e ▸ scales Y⟩

end OAI.NumberTheory.Langlands.Separation.SkyDress
