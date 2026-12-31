module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Vertical laws of the A stage

Rooms are semistable of slope zero; sectors separately semistable,
with explicit slope matrices according to the matching. Vertical
regular cuts form a sublattice of all room cuts. Using passive factors
we can move (take image or preimage; the exchange inequality accounts
for kernel costs). Products have regular **rectangles**, degree via
rank and diagonal blocks of the test matrix.

This lattice need not be rank closed. Under a positive definite test the
degree (`d`, real-valued on the lattice) is closed after extending by
`-∞`; for singular positive tests use its relative u.s.c. on the
regular locus.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
namespace Stage

variable {M : ModeAlg} {N C : Ac.{0}}
variable [Tensor N] [Abel C] [Tensor C] (S : Stage M N C)

section
variable {w w' : Ctx Noise} {E F : N}

/-- Real-valued degree, for regular cuts. -/
def d (X : M.Sq w.pos) (U : Sb (S.room w E)) : ℝ :=
  M.eval (S.g w E U) X

def rect (U : Sb (S.room w E)) (V : Sb (S.room w' F)) :
    Sb (S.room (w.pair w') (E ⊗ₒ F)) :=
  (S.join ..).hom.push (U.tensor V)

variable [Measured C]

def Visible (U : Sb (S.room w E)) : Prop :=
  U ∈ closure {U | S.Regular w E U}

open Classical in
/-- The extended-real vertical degree, `-∞` off the regular domain. -/
def extended (X : M.Sq w.pos) (U : Sb (S.room w E)) : EReal :=
  if S.Regular w E U then S.d X U else ⊥

end

variable [Measured C] [Abel N] [Measured N]

structure Laws : Prop where
  amp : S.amp.toAF.Scales 1
  len_slot (x) : len C (S.slot x) = 1

  regular_bot (w E) : S.Regular w E ⊥
  regular_top (w E) : S.Regular w E ⊤
  regular_inf {w E U V} : S.Regular w E U → S.Regular w E V → S.Regular w E (U ⊓ V)
  regular_sup {w E U V} : S.Regular w E U → S.Regular w E V → S.Regular w E (U ⊔ V)

  herm {w E U} : S.Regular w E U → (S.g w E U).IsHermitian
  g_bot (w E) : S.g w E ⊥ = 0
  g_top (w E) : S.g w E ⊤ = 0

  semistable {w E U X} : S.Regular w E U → M.PSD X → S.d X U ≤ 0
  supermod {w E U V X} : S.Regular w E U → S.Regular w E V → M.PSD X →
    S.d X U + S.d X V ≤ S.d X (U ⊔ V) + S.d X (U ⊓ V)

  model {w : Ctx Noise} {E} {X : M.Sq w.pos} : M.PD X →
    ∃ D : Degree (Sb (S.room w E)), ∀ U, D U = S.extended X U
  usc {w : Ctx Noise} {E} {X : M.Sq w.pos} : M.PSD X →
    UpperSemicontinuousOn (S.d X) {U | S.Regular w E U}

  regular_push {w E F} (f : Mor E F) {U} : S.Regular w E U →
    S.Regular w F ((S.move w f).push U)
  regular_pull {w E F} (f : Mor E F) {V} : S.Regular w F V →
    S.Regular w E ((S.move w f).pull V)
  /-- Exchange inequality (sum of degrees doesn't drop under sorting via f). -/
  exchange {w E F} (f : Mor E F) {U V X} : S.Regular w E U → S.Regular w F V → M.PSD X →
    S.d X U + S.d X V ≤
      S.d X (U ⊓ (S.move w f).pull V) + S.d X ((S.move w f).push U ⊔ V)

  regular_reindex {w w' E} (e : Ctx.Iso w w') {U} : S.Regular w E U →
    S.Regular w' E ((S.reindex e E).hom.push U)
  g_reindex {w w' E} (e : Ctx.Iso w w') {U} : S.Regular w E U →
    S.g _ _ ((S.reindex e E).hom.push U) =
      (S.g _ _ U).submatrix e.equiv.symm e.equiv.symm

  regular_rect {w w' E F U V} : S.Regular w E U → S.Regular w' F V →
    S.Regular _ _ (S.rect U V)
  g_rect {w w' E F U V} : S.Regular w E U → S.Regular w' F V →
    S.g _ _ (S.rect U V) =
      Matrix.fromBlocks (rk V • S.g _ _ U) 0 0 (rk U • S.g _ _ V)

  regular_sector {ι : Type} {w E} (r : Roster w E ι) (i) :
    S.Regular w E (S.sector r i)
  g_sector {ι : Type} {w E} (r : Roster w E ι) (i) :
    S.g _ _ (S.sector r i) = rk (S.sector r i) • (r.mat i).mean M
  sector_semistable {ι : Type} {w E} (r : Roster w E ι) (i) {U X} :
    S.Regular w E U → U ≤ S.sector r i → M.PSD X →
    S.d X U ≤ rk U * M.eval ((r.mat i).mean M) X

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
