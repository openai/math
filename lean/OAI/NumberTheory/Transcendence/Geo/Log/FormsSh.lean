module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Geo.Log.DiffSh
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Defs
import OAI.NumberTheory.Transcendence.Deep.CDGASh.Coalgebra

/-!
# Sheaf of differential forms

For `D : DiffSh P`, `D.cdga` has stalks the corresponding de Rham CDGAs.
The sheets are constructed here by the coalgebra method (the universal
property lifts the necessary coaction from generators). The characterization
is regularity of the generators. We give a universal property to map to
other CDGA sheaves; in particular we get functoriality via `Allows`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X}
variable {Y : Site} {Z : Site} {B : RingSh Y} {C : RingSh Z}
variable {P : PrelogSh A} {Q : PrelogSh B} {R : PrelogSh C}
variable {D : DiffSh P} {E : DiffSh Q} {F : DiffSh R}
variable {f : Geom Y X} {g : Geom Z Y} {a : RingSh.Map f A B} {b : RingSh.Map g B C}
variable {φ : P.Map Q a} {ψ : Q.Map R b}

/-! ## Construction via coalgebras -/

open Site (G)

variable (D)

public abbrev stalkCDGA (p : X.pt) := (D.stalk p).cdga

private abbrev stalkForms (p : X.pt) := (D.stalk p).Forms

private def u (p) : A p →+* G D.stalkForms p :=
  (G.mapRingHom fun q => (D.stalk q).of).comp {
    __ := A.sheets.coactAddHom p
    map_one' := A.sheets.global_one.coact p
    map_mul' := (Sheets.HasMul.mul (a := A.sheets)).coact p }

private lemma u_apply (p) (x : A p) :
    D.u p x = G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) := rfl

private lemma d_u (p) (x : A p) :
    (G.cdga D.stalkCDGA p).d (D.u p x) =
      G.map (fun q => (D.stalk q).Dx) (A.sheets.coact p x) := by
  rw [u_apply, G.cdga_d, G.map_map]
  change G.map (fun q y => (D.stalk q).cdga.d ((D.stalk q).of y)) _ = _
  simp

private lemma germ_sum {p : X.pt} {U : X.Obj} {I : Type*} [Fintype I]
    (w : I → X.Fam D.stalkForms U) (y : X.ptOver U p) :
    (∑ i, G.germ (w i) y) = G.germ (fun q z => ∑ i, w i q z) y := by
  refine (map_sum (G.germAddHom y) w Finset.univ).symm.trans ?_
  exact G.germ_congr (fun _ _ => by simp)

private lemma map_eq_zero {L : X.pt → Type*} {S : ∀ q, L q → Prop} {p} {x : G L p}
    (hx : G.Pred S x) (f : ∀ q, L q → D.stalkForms q)
    (hf : ∀ q y, S q y → f q y = 0) :
    G.map f x = 0 := by
  induction x, hx using G.Pred.inductionOn with
  | of_germ _ _ y h =>
    rw [G.map_germ, ← G.germ_zero y]
    exact G.germ_congr fun q z => hf q _ (h q z)

private lemma coalgebra_map (p) :
    (D.stalk p).IsMap (G.cdga D.stalkCDGA p) (D.u p)
      (fun x => G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x)) where
  mem x :=
    (G.pred_true (A.sheets.coact p x)).map (fun q _ _ => (D.stalk q).of_mem _)
  log_mem x :=
    (G.pred_true (P.sheets.coact p x)).map (fun q _ _ => (D.stalk q).Dlog_mem _)
  closed x := by
    rw [G.cdga_d, G.map_map]
    exact D.map_eq_zero (G.pred_true _) _ (fun q _ _ => (D.stalk q).d_Dlog _)
  log_mul x y := by
    rw [P.hasMul.mul.coact]
    induction P.sheets.coact p x, P.sheets.coact p y using G.inductionOn₂
    rw [G.map₂_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_add]
    exact G.germ_congr (fun q _ => (D.stalk q).Dlog_mul ..)
  α x := by
    rw [d_u, u_apply, P.good.coact]
    induction P.sheets.coact p x using G.inductionOn
    rw [G.map_germ, G.map_germ, G.map_germ, G.map_germ, ← G.germ_mul]
    exact G.germ_congr (fun q _ => (D.stalk q).Dx_α _)
  const h := by
    rw [d_u]
    exact D.map_eq_zero (D.open_const.coact h) _
      (fun q _ c => ((D.stalk q).Dx_eq_zero _).mpr ((D.stalk q).dx_const c))
  logConst h := D.map_eq_zero (D.open_logConst.coact h) _
    (fun q _ c => ((D.stalk q).Dlog_eq_zero _).mpr ((D.stalk q).dlog_const c))
  chain {n u x du} h := by
    obtain ⟨_,y,s,t,ds,hs,ht,hd,rfl,e₁,e₂,ch⟩ := D.chain_repr h
    rw [← funext e₁, ← funext e₂]
    rw [d_u, A.sheets.coact_good hs, G.map_germ]
    refine (G.germ_congr (fun q z => (D.stalk q).Dx_chain (ch q z))).trans ?_
    refine (D.germ_sum (fun i q z => (D.stalk q).of (ds i q z) *
        (D.stalk q).Dx (t i q z)) y).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => by
      rw [d_u, u_apply, A.sheets.coact_good (ht i), A.sheets.coact_good (hd i),
        G.map_germ, G.map_germ, ← G.germ_mul]

private def coaction (p) : (D.stalkCDGA p).Hom (G.cdga D.stalkCDGA p) :=
  (D.coalgebra_map p).lift

private abbrev coactionFn (p) : D.stalkForms p → G D.stalkForms p :=
  (D.coaction p).f

private lemma coaction_of (p) (x) :
    D.coactionFn p ((D.stalk p).of x) =
      G.map (fun q => (D.stalk q).of) (A.sheets.coact p x) :=
  (D.coalgebra_map p).lift_of x

private lemma coaction_Dlog (p) (x) :
    D.coactionFn p ((D.stalk p).Dlog x) =
      G.map (fun q => (D.stalk q).Dlog) (P.sheets.coact p x) :=
  (D.coalgebra_map p).lift_Dlog x

section

variable {L : X.pt → Type*} (a : Sheets L) (i : ∀ p, L p → D.stalkForms p)
variable (hi : ∀ p x, D.coactionFn p (i p x) = G.map i (a.coact p x))

include hi

private lemma counit (p x) : G.extract (D.coactionFn p (i p x)) = i p x := by
  rw [hi, G.extract_map, a.isCoaction_coact.counit]

private lemma coassoc (p x) :
    G.dup (D.coactionFn p (i p x)) = G.map D.coactionFn (D.coactionFn p (i p x)) := by
  rw [hi, G.dup_map, a.isCoaction_coact.coassoc, G.map_map, G.map_map]
  simp only [hi]

end

private lemma isCoaction : G.IsCDGACoaction D.coaction where
  counit p := (D.stalk p).hom_ext
    (D.counit A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.counit P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)
  coassoc p := (D.stalk p).hom_ext
    (D.coassoc A.sheets (fun q => (D.stalk q).of) D.coaction_of p)
    (D.coassoc P.sheets (fun q => (D.stalk q).Dlog) D.coaction_Dlog p)

private def build : CDGASh X := .ofCoalgebra D.coaction D.isCoaction

public def sheets : Sheets (fun p => D.stalkCDGA p) := D.build.sheets

@[expose] public section

/-- Sheaf of de Rham CDGAs. -/
abbrev cdga : CDGASh X where
  stalk p := (D.stalk p).cdga
  sheets := D.sheets
  additive := by exact D.build.additive
  hasMul := by exact D.build.hasMul
  open_deg := by exact D.build.open_deg
  map_sign := by exact D.build.map_sign
  map_d := by exact D.build.map_d

lemma map_of : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).of) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_of p x

instance : D.sheets.Additive := D.cdga.additive
instance : D.sheets.HasMul := D.cdga.hasMul

lemma map_Dlog : P.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dlog) := by
  rw [Sheets.map_iff_coact]
  intro p x
  change ((CDGASh.ofCoalgebra D.coaction D.isCoaction).coact p).f _ = _
  rw [CDGASh.ofCoalgebra_coact]
  exact D.coaction_Dlog p x

lemma map_Dx : A.sheets.Map D.cdga.sheets (fun p => (D.stalk p).Dx) := by
  simpa only [Diff.d_of] using D.cdga.map_d.comp D.map_of

/-! ## Universal property -/

lemma map_of_generators {T : CDGASh Y}
    (u : ∀ p, (D.cdga.stalk (f p)).Hom (T.stalk p))
    (of : (f.pullSheets A.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).of x)))
    (log : (f.pullSheets P.sheets).Map T.sheets
      (fun p x => (u p).f ((D.stalk (f p)).Dlog x))) :
    (f.pullSheets D.cdga.sheets).Map T.sheets (fun p => (u p).f) := by
  rw [CDGASh.map_iff_coact]
  rw [Geom.map_pull_iff_coact] at of log
  intro p
  apply Diff.hom_ext
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_of.coact, Geom.gOver_map]
    exact of p x
  · intro x
    change T.sheets.coact p _ = f.gOver (fun q => (u q).f) (D.cdga.sheets.coact (f p) _)
    rw [D.map_Dlog.coact, Geom.gOver_map]
    exact log p x

section Lift

variable {D} {T : CDGASh Y} {u : ∀ p, A (f p) →+* T.stalk p} {τ : ∀ p, P.M (f p) → T.stalk p}
variable (h : ∀ p, (D.stalk (f p)).IsMap (T.stalk p) (u p) (τ p))
variable (hu : (f.pullSheets A.sheets).Map T.sheets (fun p => u p))
variable (ht : (f.pullSheets P.sheets).Map T.sheets τ)

include hu ht in
def lift : CDGASh.Map f D.cdga T where
  app p := (h p).lift
  map := D.map_of_generators _ (by simpa only [Diff.IsMap.lift_of])
    (by simpa only [Diff.IsMap.lift_Dlog])

@[simp] lemma lift_app (p) : (lift h hu ht).app p = (h p).lift := rfl

end Lift

namespace Allows

variable {D}

def map (h : D.Allows E φ) : CDGASh.Map f D.cdga E.cdga where
  app p := (h p).map
  map := D.map_of_generators _
    (by simpa only [Diff.Allows.map_of] using E.map_of.comp a.good)
    (by simpa only [Diff.Allows.map_Dlog] using E.map_Dlog.comp φ.good)

@[simp] lemma map_app (h : D.Allows E φ) (p) : h.map.app p = (h p).map := rfl

lemma map_app' (h : D.Allows E φ) (p q) (e : f p = q) :
    h.map.app' p q e = (h.stalk' p q e).map := by subst q; rfl

@[simp] lemma map_id : (id D).map = .id _ :=
  CDGASh.Map.ext fun p => Diff.Allows.map_id (D := D.stalk p)

lemma map_comp (k : E.Allows F ψ) (h : D.Allows E φ) :
    (k.comp h).map = k.map.comp h.map :=
  CDGASh.Map.ext fun p => Diff.Allows.map_comp (k p) (h (g p))

lemma map_arrow_congr (h : D.Allows E φ)
    {f' : Geom Y X} {a' : RingSh.Map f' A B} {φ' : P.Map Q a'}
    (h' : D.Allows E φ')
    (e : f = f') (ea : ∀ s, a.rawMap s = a'.rawMap s) (em : ∀ s, φ.rawMap s = φ'.rawMap s) :
    h.map.arrow = h'.map.arrow := by
  cases e
  obtain rfl := RingSh.Map.ext_raw ea
  obtain rfl := PrelogSh.Map.ext_raw em
  rfl

end Allows

/-! ## Pieces as modules -/

def base : A.Equiv D.cdga.deg0 where
  stalk p := (D.stalk p).base
  good := D.map_of

@[simp] lemma base_stalk (p) : D.base p = (D.stalk p).base := rfl

@[implicit_reducible]
def piece (i : ℤ) : ModSh A where
  stalk p := (D.stalk p).cdga.Piece i
  sheets := D.cdga.pieceSheets i
  good_zero := Sheets.good_zero _ _
  good_add := Sheets.Good.add
  good_neg := Sheets.Good.neg
  good_smul h k := (D.map_of h).mul (D.cdga.map_piece_val _ k)

lemma map_dx₁ : A.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dx₁) :=
  D.map_Dx

lemma map_dlog₁ : P.sheets.Map (D.piece 1).sheets (fun p => (D.stalk p).dlog₁) :=
  D.map_Dlog

@[implicit_reducible]
def omega : ModSh A where
  stalk p := (D.stalk p).Omega
  sheets := (D.piece 1).sheets.induceOpen (fun p => (D.stalk p).gen)
    (fun p => (D.stalk p).gen.injective)
    ((Sheets.open_true _).congr (fun p x => (iff_true_intro ((D.stalk p).gen.surjective x)).symm))
  good_zero := (D.piece 1).good_zero.congr fun p _ => (map_zero (D.stalk p).gen).symm
  good_add h k := ((D.piece 1).good_add h k).congr fun p _ => (map_add (D.stalk p).gen ..).symm
  good_neg h := ((D.piece 1).good_neg h).congr fun p _ => (map_neg (D.stalk p).gen _).symm
  good_smul h k := ((D.piece 1).good_smul h k).congr fun p _ =>
    (map_smul (D.stalk p).gen ..).symm

def gen : D.omega.Equiv (D.piece 1) where
  stalk p := (D.stalk p).gen
  good := fun _ _ h => h

@[simp] lemma gen_stalk (p) : D.gen p = (D.stalk p).gen := rfl

lemma map_dx : A.sheets.Map D.omega.sheets (fun p => (D.stalk p).dx) :=
  D.map_dx₁

lemma map_dlog : P.sheets.Map D.omega.sheets (fun p => (D.stalk p).dlog) :=
  D.map_dlog₁

lemma map_ι : D.omega.sheets.Map D.cdga.sheets (fun p => (D.stalk p).ι) :=
  fun _ _ h => h

namespace Allows

variable {D}

def pieceMap (h : D.Allows E φ) (i : ℤ) : ModSh.Map a (D.piece i) (E.piece i) where
  stalk p := (h p).pieceMap i
  good := (h.map.piece i).good

@[simp] lemma pieceMap_stalk (h : D.Allows E φ) (i : ℤ) (p) :
    h.pieceMap i p = (h p).pieceMap i := rfl

def omegaMap (h : D.Allows E φ) : ModSh.Map a D.omega E.omega where
  stalk p := (h p).omegaMap
  good := fun _ _ hs =>
    (h.map.map (f.pull_map D.map_ι hs)).congr (fun p _ => (h p).map_ι _)

@[simp] lemma omegaMap_stalk (h : D.Allows E φ) (p) :
    h.omegaMap p = (h p).omegaMap := rfl

end Allows

end

end OAI.NumberTheory.Transcendence.DiffSh
