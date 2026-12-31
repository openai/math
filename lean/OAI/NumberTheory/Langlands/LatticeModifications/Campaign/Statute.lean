module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Team
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.WallCrop
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-!
# The geometry commitment to sticker pricing

A wall farm with a fixed slot view. Post vertical fees
as physical-price stickers. We state here the obligations on sampler
availability, readings, and which horizontal polarizations may pass
with which voltages. Crop convention: normalized *by* factorial;
sampler budget in unnormalized units.

`all` asks for a common sale for all players covered by a given
charge (whole farm). `sel` is the sharper localized credential for
rank displacement; it does not need this uniformity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Sampling Wall AG

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}


variable {O : Layer Q} {M : Farm O}

abbrev ordinaryAction : MulAction (l.roster B).JAllᵐᵒᵖ (l.setting B).D :=
  (l.setting B).action

abbrev ordinaryActOnStrings : MulAction (l.roster B).JAll C.Strings :=
  C.stringAction

/-- Cache the `SMul` conclusion for speedy instance search. -/
abbrev ordinarySMul : SMul (l.roster B).JAll C.Strings :=
  ordinaryActOnStrings.toSMul

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

variable {patch : Plaques (l.roster B).JAll (l.setting B).D}

def priceIndex : PlaqueRoot patch → ℝ :=
  fun r => (l.geometry.pi B).μ.real r.S / (l.geometry.pi B).vol.real ↑r.K

abbrev priceWeight : PlaqueRoot (l.setting B).plaques → ℝ :=
  priceIndex

/-- A sampler on C at a given budget. -/
structure Sale (T : Booth patch C.Strings) (budget : ℝ) : Prop where
  ball : T.ball = C.ball
  openForSale : T.OpenForSale (VG l.field.K) priceIndex Q.dim budget

structure Statute (M : Farm O) (C : Scene Q l.field)
    (patch : Plaques (l.roster B).JAll (l.setting B).D := (l.setting B).plaques) where
  crop : M.Crop
  depth : ℝ
  post : VDivR M.param → Sticker patch C.Strings
  pass : EPicR M.special.gd → Lens C → Prop

def shave
    (h : Sticker patch C.Strings) (m : ℝ) :
    Sticker patch C.Strings := fun z x => h z x - m

namespace Statute

variable (s : Statute M C patch)

def gross (J : EPicR M.special.gd) : ℝ :=
  Q.dim.factorial * s.crop.gross J

def charge (d e : VDivR M.param) (J : EPicR M.special.gd) : ℝ :=
  Q.dim.factorial * (∑ i,
    if (s.crop.row i).eval e < (s.crop.row i).eval d then s.crop.load J i else 0)

structure Proper : Prop where
  depth_pos : 0 < s.depth
  honest : s.crop.Honest
  dim : s.crop.dim = Q.dim
  positive : ∃ J, J ∈ M.special.gd.positive
  touch (z x) : ∃ t : M.param.Touch, ∀ d, s.post d z x = s.depth * t.eval d
  regular (d) : ∃ c, (s.post d).Regular C.ball c
  lc (d x) : IsLocallyConstant fun z => s.post d z x
  steady {L l} : s.pass L l → ∃ c, l.Steady c
  trap {L l} : s.pass L l → ∀ d, l.Trap (s.post d)
  all (J) (weak : J ∈ M.special.gd.weak) (ε : ℝ) (ep : 0 < ε) :
    ∃ T, Sale (C := C) (patch := patch) T (s.gross J + ε) ∧
      ∀ L l, s.pass L l → ∀ d e, ∀ t : ℝ, 0 < t →
        t • J - (L - M.cl d) ∈ M.special.gd.weak →
        l.Flashes T (s.post d) (s.post e) t
  sel {L l} (passed : s.pass L l) (d e J)
      (eligible : ∀ i, (s.crop.row i).eval e < (s.crop.row i).eval d →
          Farm.Mild (s.crop.row i) J ∧ Farm.Mild (s.crop.row i) (J - (L - M.cl d)))
      (m ε : ℝ) (mp : 0 < m) (ep : 0 < ε) :
    ∃ T, Sale (C := C) (patch := patch) T (s.charge d e J + ε) ∧
      l.Flashes T (shave (s.post d) m) (s.post e) 1

structure Long : Prop where
  long (J) (weak : J ∈ M.special.gd.weak)
      (ε : ℝ) (ep : 0 < ε) :
    ∃ T, Sale (C := C) (patch := patch) T (s.gross J + ε) ∧
      ∀ L l, s.pass L l → J - L ∈ M.special.gd.weak →
      ∃ ξ > 0, ∀ A : ℝ, ∃ K : ℝ, A < K ∧
        l.Shot T (fun _ _ => K) (fun _ _ => 0) 1 1 ξ 0

end Statute
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
