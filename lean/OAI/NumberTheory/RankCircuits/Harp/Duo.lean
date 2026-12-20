/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Cable
public import OAI.NumberTheory.RankCircuits.Harp.Imprint
public import OAI.NumberTheory.RankCircuits.Harp.Spend
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern
set_option synthInstance.maxSize 4096
variable {z : Archive} [z.Ukulele]
variable {I J C : NSA.Obj.{0}}
variable {c : ToneSpace z.E ⟶ᵢ C} {h : Book z.E J} {x : Book z.E I} {w : Weight I}
  {P Q : z.Z.Pt}

variable {τ : topS.R}

theorem Imprint.fare (s : z.Imprint c h x w τ P Q) {v : Line z.E} (a : Soft v)
    {p q : IPred (IPred I)} {d n : ℕˢ}
    (buy : Buys (oneBook v) (score c h x p) (score c h x q))
    (md : topS.Mod d) (bd : ∀ r, r ∈ p → accent w IPred.fullP r ≤ d)
    (mn : topS.Mod n) (bn : ∀ r, r ∈ q → accent w IPred.fullP r ≤ n) :
    z.noise v P (P.shift (topS.res n * τ)) ≤ Q.tr - P.tr + topS.res d * τ := by
  have t : 0 ≤ topS.res d * τ := mul_nonneg (by rtrop) s.nonneg
  have eq : Q.tr - P.tr + topS.res d * τ = (Q.shift (topS.res d * τ)).tr - P.tr := by
    rw [Pt.tr_shift,z.mass_Z]; ring
  rw [eq]
  refine spend a (portable_score c p s.portable s.small s.cheap)
    (portable_score c q s.portable s.small s.cheap) buy
    (fun _ f => s.reach f _ bd md) (fun _ f => ?_)
  exact (s.reach f _ bn mn).mono le_rfl (Pt.shift_mono
    ((Pt.shift_zero Q).ge.trans (Pt.shift_mono le_rfl t)) le_rfl)

open Atlas

private theorem short_through {k : ℕˢ} (m : topS.Mod k) : topS.Small (Through k) := by
  apply Scale.small_hFin
  push_cast; trop

/-- Two-variable fare with exact low transmission. -/
theorem cable_fare {a b v : Line z.E} {k l d n : ℕˢ} {p q : IPred (IPred I)}
    (va : Vivid a) (vb : Vivid b) (sv : Soft v)
    (mk : topS.Mod k) (ml : topS.Mod l)
    (small : alto.Small I) (mild : z.Mellow c P)
    (nn : 0 ≤ τ) (cheap : ∀ i, Vivid (x i))
    (paid : ∀ i, z.Transmits (x i) P (P.shift (topS.res (w i) * τ)))
    (buy : Buys (oneBook v) (score c (cable a b k l) x p)
      (score c (cable a b k l) x q))
    (md : topS.Mod d) (bd : ∀ r, r ∈ p → accent w IPred.fullP r ≤ d)
    (mn : topS.Mod n) (bn : ∀ r, r ∈ q → accent w IPred.fullP r ≤ n) :
    z.noise v P (P.shift (topS.res n * τ)) ≤
      topS.res d * τ + topS.res k * z.noise a P P + 2 * (topS.res l * z.noise b P P) := by
  have := short_through mk
  have := short_through ml
  obtain ⟨Y,r,zY,f,high⟩ := grow va mk P
  obtain ⟨W,lW,zW,g,low⟩ := erode vb ml (X:=P)
  have s : z.Imprint c (cable a b k l) x w τ W Y :=
    ⟨small,inferInstance,nn,zW.mellow mild,zY.mellow mild,
     (fun t => by
       rw [cable_apply]
       exact (high _ (hval_le _)).comp (low _ (hval_le _))),
     fun i => zW.through (cheap i) _ (paid i),
     fun i => zY.through (cheap i) _ (paid i)⟩
  have t := s.fare sv buy md bd mn bn
  have e := z.noise_release v lW (topS.res n * τ)
  linarith only [f,g,t,e]

end OAI.NumberTheory.RankCircuits.Archive
