/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Board.Dust

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}
variable {S : Obj.{0}} {m : ℕˢ}

/-- Any axis of working size satisfies even a modest log-cardinality
budget. -/
lemma Vol.log_small (hm : Vol m) :
    hlog (hcard (HFin m)) ≺ Q 0 := by
  rw [show hcard (HFin m) = m by standardize; simp]
  have he : (m:ℝˢ) ≤ Q 1000000001 := by trop only [hm]
  have hp := Q_pos 1000000001
  have h : hlog m = 0 ∨ 0 ≤ hlog m ∧ hlog m ≤ hlog (Q 1000000001) := by
    standardize with he hp
    cases m with
    | zero => simp
    | succ _ => exact .inr ⟨Real.log_nonneg (by exact_mod_cast Nat.succ_pos _),
        Real.log_le_log (by positivity) he⟩
  trop only [h]

lemma Vol.test (h : Vol m) : Testable (HFin m) := by
  rw [testable_iff_card,hcard_hFin]
  trop

@[internal] def hpPass (x : HP S (HFin m)) (d : ℕˢ) : zMat S :=
  ★(x.infM (passM m d))

lemma hpPass_eq (x : HP S (HFin m)) (d : ℕˢ) :
    hpPass x d = hpInf x (zPas m * zMask (toggle (lastRows m d))) := by
  standardize; simp [passM,Nat.lt_sub_iff_add_lt]


lemma LoadsMat.mask [HIdx S] (c : Swatch S) : LoadsMat (zMask c) :=
  .of_limited (by rw [zHt_mask]; trop)

lemma Vol.pas (hm : Vol m) : LoadsMat (zPas m) := by
  have h : zHt (zPas m) ≤ 3*m := by standardize; exact zHeight_pasM m
  trop only [h,hm,zHt_nonneg (zPas m)]

lemma Vol.diff (hm : Vol m) : LoadsMat (zDiff m) := by
  have h : zHt (zDiff m) ≤ 2*m := by standardize; exact zHeight_diffM m
  trop only [h,hm,zHt_nonneg (zDiff m)]

lemma Vol.pass [HFinite S] (hm : Vol m) (x : HP S (HFin m)) (d : ℕˢ) :
    LoadsMat (hpPass x d) :=
  hpPass_eq x d ▸ (hm.pas.mul (.mask _)).inf x


lemma Dust.cancel {f g p q : X.End} (hp : Dust (p*q) 1) (h : Dust (f*p) (g*p)) :
    Dust f g :=
  have k := h.mul_right q
  have k' : Dust (f*1) (g*1) :=
    (hp.symm.mul_left f).trans
      ((by simpa only [mul_assoc] using k : Dust (f*(p*q)) (g*(p*q))).trans (hp.mul_left g))
  by simpa using k'

lemma Board.Fueled.dust_pass [HIdx S] {b : Board S X} (hb : b.Fueled)
    (hG : G.Mod (Q 1000000))
    (x : HP S (HFin m)) (hm : Vol m)
    (d : ℕˢ) (hd : (d:ℝˢ) ≺ₐ[Q 1000000] m)
    {f g : X.End} (h : f * b.seat (hpPass x d) = g * b.seat (hpPass x d)) :
    Dust f g := by
  have hp : 0 < m := by exact_mod_cast (show (0:ℝˢ) < m by trop)
  have : Nonempty (HFin m) := by standardize with hp; exact ⟨⟨0,hp⟩⟩
  have := hm.test
  let b' := b.focus x
  have hb' : b'.Covers LoadsMat := (hb.focus x).toCovers
  let c := lastRows m d
  have hm0 : Dust (b'.mask c) 0 := by
    have z := hb'.rank_mask (by trop only [hG, hm.log_small]) c
    apply Dust.of_small hG z
    rw [density_lastRows (by exact_mod_cast (show (d:ℝˢ) ≤ m by trop))]
    trop only [hd]

  have hm1 : Dust (b'.mask (toggle c)) 1 := by
    simpa only [hb'.mask_add_toggle,zero_add] using
      (hm0.add (Dust.refl (b'.mask (toggle c)))).symm
  refine Dust.cancel (q := b'.seat (zDiff m)) ?_ (Dust.of_eq h)
  rw [hpPass_eq]
  have rw1 : zPas m * zDiff m = 1 := by standardize; exact pasM_mul_diffM m
  change Dust (b'.seat (zPas m * zMask (toggle c)) * _) 1
  rw [hb'.mul hm.pas (.mask _)]
  refine ((hm1.mul_left _).mul_right _).trans ?_
  rw [mul_one, ← hb'.mul hm.pas hm.diff,rw1,hb'.one]
  exact Dust.refl _

end OAI.NumberTheory.RankCircuits.Pas
