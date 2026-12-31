module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Store

/-!
Jets representing grains across widths. Core equations uniquely specifying transitions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}

def Slabs.pad (P : Slabs C A) (H K : ℝ) : Mor (P.slab H) (P.slab K) :=
  P.shrink H K (dotOne none (H-K))

variable (s g)

structure Rep (w : ℝ) (J : Band Y) (X : Win C) (e : ∀ H, Mor X (P.slab H)) : Prop where
  nonneg : 0 ≤ w*s.L
  law : Win.Law X (s.n * mass w J)
  range {H} (hH : 0 ≤ H) (a b) : ((e H).seg a b).range = g H w J a b
  monic {H} (wide : w*s.L ≤ H) (a b) : ((e H).seg a b).Monic
  pad {H K} (hK : 0 ≤ K) (le : K ≤ H) : e H ≫ₐ P.pad H K = e K

structure Core (Q : Jets Y P) : Prop where
  store : Store P s g
  rep {w J} (hw : 0 ≤ w) (hJ : s.Fits J) :
    Rep s g w J (Q.jet w J) (fun H => Q.emit H w J)
  send {w u J K H} (hw : 0 ≤ w) (hwu : w ≤ u) (hJK : J ≤ K) (hK : s.Fits K)
      (hH : 0 ≤ H) :
    Q.send w J u K ≫ₐ Q.emit H u K = Q.emit H w J
  T {x H K w J} (hx : Increment H K x) (hw : 0 ≤ w) (hJ : s.Fits J) :
    Q.T x w J ≫ₐ Q.emit K w J = Q.emit H w J ≫ₐ P.shrink H K x

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
