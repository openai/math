module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.Defs
public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Coalgebra
public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh

/-!
# Godement comonad on trays

We lift the Godement comonad G to PD trays. For example, divided
powers of germs are taken pointwise on representatives which lie
in the PD ideal. Degrees and filtration are lifted using `G.Pred`.

This will allow us to construct sheaves via coalgebras on stalks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
namespace Site.G

variable {S : Site} {p : S.pt} {U : S.Obj}

lemma germ_sumFam {R : S.pt → Type*} [∀ q, AddCommMonoid (R q)]
    {ι : Type*} (s : Finset ι) (f : ι → S.Fam R U) (x : S.ptOver U p) :
    germ (fun q y => ∑ i ∈ s, f i q y) x = ∑ i ∈ s, germ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [germ_zero]
  | @insert i s hi ih => simp [hi, germ_add, ih]

section
variable {R : S.pt → Type*} [∀ q, CommRing (R q)]

def ideal (I : ∀ q, Ideal (R q)) (p : S.pt) : Ideal (G R p) where
  carrier := {x | Pred (fun q y => y ∈ I q) x}
  zero_mem' := pred_global p (fun _ => zero_mem _)
  add_mem' hx hy := Pred.map₂ hx hy (fun _ _ _ => add_mem)
  smul_mem' a _ hx := (pred_true a).map₂ hx (fun q _ _ _ => (I q).mul_mem_left _)

lemma mem_ideal (I : ∀ q, Ideal (R q)) (x : G R p) :
    x ∈ ideal I p ↔ Pred (fun q y => y ∈ I q) x := Iff.rfl

variable {I : ∀ q, Ideal (R q)} (d : ∀ q, DividedPowers (I q))

open scoped Classical in
def dpow (n : ℕ) (x : G R p) :=
  if x ∈ ideal I p then map (fun q => d q n) x else 0

lemma dpow_eq (n : ℕ) {x : G R p} (hx : x ∈ ideal I p) :
    dpow d n x = map (fun q => d q n) x :=
  ite_eq_left hx

lemma dpow_mem {n : ℕ} (hn : n ≠ 0) {x : G R p} (hx : x ∈ ideal I p) :
    dpow d n x ∈ ideal I p := by
  rw [dpow_eq d _ hx]
  exact Pred.map hx (fun q _ => (d q).dpow_mem hn)

def dividedPowers (p : S.pt) : DividedPowers (ideal I p) where
  dpow := dpow d
  dpow_null hx := ite_eq_right hx
  dpow_mem hn hx := dpow_mem d hn hx
  dpow_zero {x} hx := by
    rw [dpow_eq d _ hx]
    rw [mem_ideal] at hx
    induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
    rw [map_germ, ← germ_one y]
    exact germ_congr (fun q _ => (d q).dpow_zero (hs ..))
  dpow_one {x} hx := by
    rw [dpow_eq d _ hx]
    exact (Pred.congr hx (fun q _ => (d q).dpow_one)).trans (map_id x)
  dpow_add {n x y} hx hy := by
    rw [dpow_eq d _ (add_mem hx hy)]
    simp only [dpow_eq d _ hx, dpow_eq d _ hy]
    rw [mem_ideal] at hx hy
    induction x, hx, y, hy using Pred.inductionOn₂ with | _ _ _ _ _ hs ht =>
    simp only [← germ_add, map_germ, ← germ_mul, ← germ_sumFam]
    exact germ_congr (fun q _ => (d q).dpow_add (hs ..) (ht ..))
  dpow_mul {n a x} hx := by
    rw [dpow_eq d _ ((ideal I p).mul_mem_left _ hx), dpow_eq d _ hx]
    rw [mem_ideal] at hx
    have ha := pred_true a
    induction a, ha, x, hx using Pred.inductionOn₂ with | _ _ _ _ _ _ hs =>
    simp only [← germ_mul, map_germ, ← germ_npow]
    exact germ_congr (fun q _ => (d q).dpow_mul (hs ..))
  mul_dpow {m n x} hx := by
    simp only [dpow_eq d _ hx]
    rw [mem_ideal] at hx
    induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
    rw [← germ_natCast _ y]
    simp only [map_germ, ← germ_mul]
    exact germ_congr (fun q _ => (d q).mul_dpow (hs ..))
  dpow_comp {m n x} hn hx := by
    rw [dpow_eq d _ (dpow_mem d hn hx), dpow_eq d _ hx, dpow_eq d _ hx]
    rw [mem_ideal] at hx
    induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
    rw [← germ_natCast _ y]
    simp only [map_germ, ← germ_mul]
    exact germ_congr (fun q _ => (d q).dpow_comp hn (hs ..))

end

def dgIdeal {A : S.pt → CDGA} (I : ∀ q, (A q).DGIdeal) (p : S.pt) :
    (cdga A p).DGIdeal where
  toAddSubgroup := addSubgroup (fun q => (I q).toAddSubgroup) p
  mul_mem_left' a _ hx := (pred_true a).map₂ hx (fun q _ _ _ => (I q).mul_mem_left _)
  mul_mem_right' a _ hx := Pred.map₂ hx (pred_true a) (fun q _ _ h _ => (I q).mul_mem_right _ h)
  sign_mem' h := Pred.map h (fun q _ => (I q).sign_mem)
  d_mem' h := Pred.map h (fun q _ => (I q).d_mem)

/-! ## Tray of germs -/

variable (A : S.pt → Tray)

abbrev GT := G (fun q => A q)
abbrev GM := G (fun q => (A q).log.M)
abbrev GR := G (fun q => (A q).deg0)

namespace BuildTray

abbrev body := cdga (fun q => A q)

abbrev d0 (p : S.pt) : GR A p ≃+* (body A p).deg0 :=
  gaDeg0Equiv (fun q => A q) p

abbrev fil (p : S.pt) (i : ℕ) : (body A p).DGIdeal :=
  dgIdeal (fun q => (A q).F i) p

lemma mem_fil (i : ℕ) (x : GR A p) :
    d0 A p x ∈ (fil A p i).deg0 ↔ Pred (fun q y => y ∈ ((A q).F i).deg0) x :=
  pred_map_iff (fun _ => GA.Piece.val) x

lemma ideal_map (p : S.pt) :
    Ideal.map (d0 A p) (ideal (fun q => (A q).J) p) = (fil A p 1).deg0 := by
  have h : ideal (fun q => (A q).J) p = Ideal.comap (d0 A p) (fil A p 1).deg0 :=
    Ideal.ext fun x => (mem_fil A 1 x).symm
  rw [h, Ideal.map_comap_of_surjective _ (d0 A p).surjective]

def pd (p : S.pt) : DividedPowers (fil A p 1).deg0 :=
  .ofRingEquiv (ideal_map A p) (dividedPowers (fun q => (A q).pd) p)

lemma pd_d0 (n : ℕ) {x : GR A p} (hx : Pred (fun q y => y ∈ (A q).J) x) :
    pd A p n (d0 A p x) = d0 A p (map (fun q => (A q).pd n) x) := by
  rw [pd, DividedPowers.ofRingEquiv_dpow_apply]
  exact congrArg _ (dpow_eq _ _ hx)

lemma d0_val (x : GR A p) :
    (d0 A p x).val = map (fun _ => GA.Piece.val) x := rfl

lemma d_eq (x : GT A p) :
    (body A p).d x = map (fun q => (A q).d) x := rfl

lemma d_dpow (n : ℕ) {x} (hx : x ∈ (fil A p 1).deg0) :
    (body A p).d (pd A p (n+1) x) = pd A p n x • (body A p).d x := by
  obtain ⟨x, rfl⟩ := (d0 A p).surjective x
  rw [mem_fil] at hx
  rw [pd_d0 A _ hx, pd_d0 A _ hx, GA.deg0_smul, d0_val, d0_val, d0_val, d_eq, d_eq]
  induction x, hx using Pred.inductionOn with | _ _ _ _ hs =>
  simp only [map_germ]
  rw [← germ_mul]
  exact germ_congr (fun q _ => (A q).d_dpow n (hs ..))

@[implicit_reducible]
def frame (p : S.pt) : Tray.Frame where
  toCDGA := body A p
  nonneg := ga_nonneg _ (fun q => (A q).nonneg)
  F := fil A p
  F_zero := top_unique fun x _ => (pred_true x).mono (by simp)
  F_anti _ _ h _ hx := Pred.mono hx (fun q _ k => (A q).F_anti h k)
  F_mul hx hy := Pred.map₂ hx hy (fun q _ _ => (A q).F_mul)
  deg_F h := Pred.mono h (fun q _ => (A q).deg_F)
  shadow x := by
    change GT A p at x
    induction x using inductionOn with | _ U s y =>
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice
      (fun z => (A q).shadow (s q z)))
    refine ⟨d0 A p (germ t y), ?_⟩
    rw [d0_val, map_germ, ← germ_sub]
    exact pred_germ y ht
  pd := pd A p
  F_dpow {i x} n hi hx := by
    obtain ⟨x, rfl⟩ := (d0 A p).surjective x
    rw [mem_fil] at hx
    rw [pd_d0 A _ (hx.mono (fun q _ k => (A q).F_anti hi k)), mem_fil]
    exact hx.map (fun q _ => (A q).F_dpow n hi)
  d_dpow := d_dpow A

lemma unitOK : (frame A p).UnitOK := by
  intro x hx
  obtain ⟨x, rfl⟩ := (d0 A p).surjective x
  have h := (mem_fil A 1 x).mp hx
  clear hx
  rw [← map_one (d0 A p), ← map_add]
  refine IsUnit.map _ ?_
  induction x, h using Pred.inductionOn with | _ _ s y hs =>
  refine (Units.mkOfMulEqOne _ (germ (fun q z => (((A q).unitOK (hs q z)).unit⁻¹).val) y)
    ?_).isUnit
  rw [← germ_one y, ← germ_add, ← germ_mul]
  exact germ_congr (fun q z => ((A q).unitOK (hs q z)).mul_val_inv)

lemma log_push {R : Type*} [CommRing R] {P : Prelog R} (h : P.IsLog)
    {B : Type*} [CommRing B] (e : R ≃+* B) : (P.push (e : R →+* B)).IsLog := by
  intro u
  obtain ⟨m, hm, k⟩ := h (Units.map e.symm u)
  change P.α m = e.symm u at hm
  refine ⟨m, e.eq_symm_apply.mp hm, fun n hn => k n (e.eq_symm_apply.mpr hn)⟩

abbrev log (p : S.pt) : Prelog (body A p).deg0 :=
  (prelog (fun q => (A q).log) p).push (d0 A p)

lemma log_α (m : GM A p) :
    (log A p).α m = d0 A p (map (fun q => (A q).log.α) m) := rfl

end BuildTray
open BuildTray

lemma cancel_commMonoid (M : S.pt → Type*) [∀ q, CommMonoid (M q)] [∀ q, IsCancelMul (M q)] :
    IsCancelMul (G M p) := by
  have : IsLeftCancelMul (G M p) := by
    constructor
    intro a b c
    induction a, b, c using inductionOn₃
    beta_reduce
    rw [← germ_mul, ← germ_mul, germ_eq, germ_eq]
    rintro ⟨_, _, _, e, h⟩
    exact ⟨_, _, _, e, fun q z => mul_left_cancel (h q z)⟩
  exact CommMagma.IsLeftCancelMul.toIsCancelMul _

@[implicit_reducible]
def tray (p : S.pt) : Tray where
  toFrame := frame A p
  unitOK := unitOK A
  log := log A p
  isLog := log_push (prelog_isLog (fun q => (A q).isLog) p) _
  cancel := cancel_commMonoid (fun q => (A q).log.M)
  dlog := map (fun q => (A q).dlog)
  dlog_mem m := (pred_true m).map (fun q _ _ => (A q).dlog_mem _)
  d_dlog m := by
    change (body A p).d _ = _
    rw [d_eq, map_map]
    change GM A p at m
    induction m using inductionOn
    simp [germ_zero]
  dlog_mul m n := by
    change GM A p at m n
    induction m, n using inductionOn₂
    simp [← germ_mul, germ_add]
  d_α m := by
    change (body A p).d _ = _
    rw [GA.deg0_smul, log_α, d0_val, d_eq]
    change GM A p at m
    induction m using inductionOn
    simp only [map_germ]
    rw [← germ_mul]
    exact germ_congr (fun q _ => (A q).d_α _)

abbrev trayD0 (p : S.pt) : GR A p ≃+* (tray A p).deg0 := d0 A p

lemma trayD0_val (x : GR A p) :
    (trayD0 A p x).val = map (fun _ => GA.Piece.val) x := rfl

lemma trayD0_mem (x : GR A p) :
    trayD0 A p x ∈ (tray A p).J ↔ Pred (fun q y => y ∈ (A q).J) x :=
  mem_fil A 1 x

lemma tray_α (m : GM A p) :
    (tray A p).log.α m = trayD0 A p (map (fun q => (A q).log.α) m) := rfl

lemma tray_α_val (m : GM A p) :
    ((tray A p).log.α m).val = map (fun q x => ((A q).log.α x).val) m := by
  rw [tray_α, trayD0_val, map_map]

lemma tray_dlog (m : GM A p) :
    (tray A p).dlog m = map (fun q => (A q).dlog) m := rfl

lemma tray_F (i : ℕ) (x : GT A p) :
    x ∈ (tray A p).F i ↔ Pred (fun q y => y ∈ (A q).F i) x := Iff.rfl

lemma tray_pd (n : ℕ) {x : GR A p} (hx : Pred (fun q y => y ∈ (A q).J) x) :
    (tray A p).pd n (trayD0 A p x) = trayD0 A p (map (fun q => (A q).pd n) x) :=
  pd_d0 A n hx

lemma tray_at {L : ℕ∞} (h : ∀ q, (A q).At L) (p : S.pt) : (tray A p).At L := by
  intro i hi
  refine le_bot_iff.mp fun x hx => ?_
  rw [tray_F] at hx
  induction x, hx using Pred.inductionOn with | _ _ _ y hs =>
  change germ _ y = 0
  rw [← germ_zero y]
  exact germ_congr (fun q z => (h q).eq_zero hi (hs q z))

/-! ## Counit and comultiplication -/

abbrev trayBase (q : S.pt) : CDGA := A q

lemma extractTray_d0_aux (x : GR A p) :
    (extractCDGA (trayBase A) p).f0 (trayD0 A p x) = extract x :=
  GA.Piece.ext (extract_map (fun _ => GA.Piece.val) x)

def extractTray (p : S.pt) : (tray A p).Hom (A p) where
  toCDGA := extractCDGA (trayBase A) p
  map_F := Pred.extract
  map_dpow n x hx := by
    obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
    rw [trayD0_mem] at hx
    rw [tray_pd A _ hx, extractTray_d0_aux, extractTray_d0_aux, extract_map]
  log := {
    map := extractMulHom
    comm := by
      intro m
      change (A p).log.α (extract m) = (extractCDGA (trayBase A) p).f0 _
      rw [tray_α, extractTray_d0_aux, extract_map]
  }
  map_dlog := extract_map (fun q => (A q).dlog)

lemma extractTray_d0 (x : GR A p) :
    (extractTray A p).f0 (trayD0 A p x) = extract x := extractTray_d0_aux A x

lemma extractTray_f (x : GT A p) : (extractTray A p).f x = extract x := rfl

lemma extractTray_map (x : GM A p) : (extractTray A p).map x = extract x := rfl

lemma dupTray_d0_aux (x : GR A p) :
    (dupCDGA (trayBase A) p).f0 (trayD0 A p x) =
      trayD0 (tray A) p (map (fun q => trayD0 A q) (dup x)) := by
  apply GA.Piece.ext
  change dup (trayD0 A p x).val = _
  rw [trayD0_val, trayD0_val, dup_map, map_map]
  rfl

def dupTray (p : S.pt) : (tray A p).Hom (tray (tray A) p) where
  toCDGA := dupCDGA (trayBase A) p
  map_F := Pred.dup
  map_dpow n x hx := by
    obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
    rw [trayD0_mem] at hx
    rw [tray_pd A _ hx, dupTray_d0_aux, dupTray_d0_aux]
    rw [tray_pd (tray A) _ (hx.dup.map (fun _ x => (trayD0_mem A x).mpr)),
      dup_map, map_map, map_map]
    exact congrArg _ (hx.dup.congr (fun _ _ h => (tray_pd A _ h).symm))
  log := {
    map := dupMulHom
    comm := by
      intro m
      change (tray (tray A) p).log.α (dup m) = (dupCDGA (trayBase A) p).f0 _
      rw [tray_α, tray_α, dupTray_d0_aux, dup_map, map_map]
      rfl
  }
  map_dlog := dup_map (fun q => (A q).dlog)

lemma dupTray_d0 (x : GR A p) :
    (dupTray A p).f0 (trayD0 A p x) =
      trayD0 (tray A) p (map (fun q => trayD0 A q) (dup x)) :=
  dupTray_d0_aux A x

lemma dupTray_f (x : GT A p) : (dupTray A p).f x = dup x := rfl

lemma dupTray_map (x : GM A p) : (dupTray A p).map x = dup x := rfl

/-! ## Maps -/

variable {A} {B : S.pt → Tray} {C : S.pt → Tray}

section
variable (u : ∀ q, (A q).Hom (B q))

abbrev mapBody := mapCDGA (A := trayBase A) (B := trayBase B) (fun q => (u q).toCDGA)

lemma mapBody_d0 (x : GR A p) :
    (mapBody u p).f0 (trayD0 A p x) = trayD0 B p (map (fun q => (u q).f0) x) := by
  apply GA.Piece.ext
  change map (fun q => (u q).f) (trayD0 A p x).val = _
  rw [trayD0_val, trayD0_val, map_map, map_map]
  rfl

def mapTray (p : S.pt) : (tray A p).Hom (tray B p) where
  toCDGA := mapBody u p
  map_F h := Pred.map h (fun q _ => (u q).map_F)
  map_dpow n x hx := by
    obtain ⟨x, rfl⟩ := (trayD0 A p).surjective x
    rw [trayD0_mem] at hx
    rw [tray_pd A _ hx, mapBody_d0, mapBody_d0,
      tray_pd B _ (hx.map (fun q _ => (u q).map_J)), map_map, map_map]
    exact congrArg _ (hx.congr (fun q _ => (u q).map_dpow n))
  log := {
    map := mapMulHom (fun q => (u q).map)
    comm := by
      intro m
      change (tray B p).log.α (map (fun q => (u q).map) m) = (mapBody u p).f0 _
      rw [tray_α, tray_α, mapBody_d0, map_map, map_map]
      simp only [Tray.Hom.comm]
  }
  map_dlog m := by
    change map (fun q => (u q).f) _ = (tray B p).dlog (map (fun q => (u q).map) m)
    rw [tray_dlog, tray_dlog, map_map, map_map]
    simp only [Tray.Hom.map_dlog]

lemma mapTray_d0 (x : GR A p) :
    (mapTray u p).f0 (trayD0 A p x) = trayD0 B p (map (fun q => (u q).f0) x) :=
  mapBody_d0 u x

lemma mapTray_f (x : GT A p) : (mapTray u p).f x = map (fun q => (u q).f) x := rfl

lemma mapTray_map (x : GM A p) : (mapTray u p).map x = map (fun q => (u q).map) x := rfl

end

variable {T : Site} {D : T.pt → Tray}

section
variable (f : Geom T S) {p : T.pt}
variable (u : ∀ q, (A (f q)).Hom (D q))

abbrev overBody := overCDGA (A := trayBase A) (D := trayBase D) f (fun q => (u q).toCDGA)

lemma overBody_d0 (x : GR A (f p)) :
    (overBody (A := A) f u p).f0 (trayD0 A (f p) x) =
      trayD0 D p (f.gOver (fun q => (u q).f0) x) := by
  apply GA.Piece.ext
  change f.gOver (fun q => (u q).f) (trayD0 A (f p) x).val = _
  rw [trayD0_val, trayD0_val, Geom.gOver_map, Geom.map_gOver]
  rfl

def overTray (p : T.pt) : (tray A (f p)).Hom (tray D p) where
  toCDGA := overBody (A := A) f u p
  map_F h := Pred.map (f.gMap_pred h) (fun q _ => (u q).map_F)
  map_dpow n x hx := by
    obtain ⟨x, rfl⟩ := (trayD0 A (f p)).surjective x
    rw [trayD0_mem] at hx
    have h' : Pred (fun q y => y ∈ (D q).J) (f.gOver (fun q => (u q).f0) x) :=
      (f.gMap_pred hx).map (fun q _ => (u q).map_J)
    rw [tray_pd A _ hx, overBody_d0, overBody_d0, tray_pd D _ h', Geom.gOver_map, Geom.map_gOver]
    unfold Geom.gOver
    exact congrArg _ ((f.gMap_pred hx).congr (fun q _ => (u q).map_dpow n))
  log := {
    map := f.gOverMulHom (fun q => (u q).map)
    comm := by
      intro m
      change (tray D p).log.α (f.gOver (fun q => (u q).map) m) = (overBody (A := A) f u p).f0 _
      rw [tray_α, tray_α, overBody_d0, Geom.gOver_map, Geom.map_gOver]
      simp only [Tray.Hom.comm]
  }
  map_dlog m := by
    change f.gOver (fun q => (u q).f) ((tray A (f p)).dlog m) =
      (tray D p).dlog (f.gOver (fun q => (u q).map) m)
    rw [tray_dlog, tray_dlog, Geom.gOver_map, Geom.map_gOver]
    simp only [Tray.Hom.map_dlog]

lemma overTray_d0 (x : GR A (f p)) :
    (overTray (A := A) f u p).f0 (trayD0 A (f p) x) = trayD0 D p (f.gOver (fun q => (u q).f0) x) :=
  overBody_d0 f u x

lemma overTray_f (x : GT A (f p)) :
    (overTray (A := A) f u p).f x = f.gOver (fun q => (u q).f) x := rfl

lemma overTray_map (x : GM A (f p)) :
    (overTray (A := A) f u p).map x = f.gOver (fun q => (u q).map) x := rfl

end

lemma mapTray_id (A : S.pt → Tray) (p : S.pt) :
    mapTray (fun q => .id (A q)) p = .id _ :=
  Tray.Hom.ext (map_id (A := fun q => A q)) (map_id (A := fun q => (A q).log.M))

lemma overTray_id (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    overTray (A := A) (.id S) u p = mapTray u p :=
  Tray.Hom.ext (Geom.id_gOver (fun q => (u q).f) p) (Geom.id_gOver (fun q => (u q).map) p)

lemma mapTray_comp (v : ∀ q, (B q).Hom (C q)) (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (mapTray v p).comp (mapTray u p) = mapTray (fun q => (v q).comp (u q)) p :=
  Tray.Hom.ext (map_map (fun q => (v q).f) (fun q => (u q).f))
    (map_map (fun q => (v q).map) (fun q => (u q).map))

lemma extractTray_mapTray (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (extractTray B p).comp (mapTray u p) = (u p).comp (extractTray A p) :=
  Tray.Hom.ext (extract_map (fun q => (u q).f)) (extract_map (fun q => (u q).map))

lemma dupTray_mapTray (u : ∀ q, (A q).Hom (B q)) (p : S.pt) :
    (dupTray B p).comp (mapTray u p) = (mapTray (mapTray u) p).comp (dupTray A p) :=
  Tray.Hom.ext (dup_map (fun q => (u q).f)) (dup_map (fun q => (u q).map))

lemma overTray_mapTray (f : Geom T S) (v : ∀ q, (B (f q)).Hom (D q))
    (u : ∀ q, (A q).Hom (B q)) (p : T.pt) :
    (overTray (A := B) f v p).comp (mapTray u (f p)) =
      overTray (A := A) f (fun q => (v q).comp (u (f q))) p := by
  apply Tray.Hom.ext
  · intro x
    exact f.gOver_map (p := p) (A := fun q => (B q).carrier) (X := fun q => (D q).carrier)
      (fun q a => (v q).f a) (fun q a => (u q).f a) x
  · intro x
    exact f.gOver_map (p := p) (A := fun q => (B q).log.M) (X := fun q => (D q).log.M)
      (fun q a => (v q).map a) (fun q a => (u q).map a) x

lemma mapTray_overTray {E : T.pt → Tray} (f : Geom T S) (v : ∀ q, (D q).Hom (E q))
    (u : ∀ q, (A (f q)).Hom (D q)) (p : T.pt) :
    (mapTray v p).comp (overTray (A := A) f u p) =
      overTray (A := A) f (fun q => (v q).comp (u q)) p :=
  Tray.Hom.ext
    (f.map_gOver (A := fun q => A q) (fun q => (u q).f) (fun q => (v q).f))
    (f.map_gOver (A := fun q => (A q).log.M) (fun q => (u q).map) (fun q => (v q).map))

/-! ## Coactions -/

structure IsTrayCoaction (u : ∀ q, (A q).Hom (tray A q)) : Prop where
  counit (p : S.pt) : (extractTray A p).comp (u p) = .id _
  coassoc (p : S.pt) : (dupTray A p).comp (u p) = (mapTray u p).comp (u p)

variable {u : ∀ q, (A q).Hom (tray A q)}

lemma IsTrayCoaction.f (h : IsTrayCoaction u) :
    IsCoaction (A := fun q => A q) (fun q => (u q).f) :=
  ⟨fun p => Tray.Hom.congr_f (h.counit p), fun p => Tray.Hom.congr_f (h.coassoc p)⟩

lemma IsTrayCoaction.map (h : IsTrayCoaction u) :
    IsCoaction (A := fun q => (A q).log.M) (fun q => (u q).map) :=
  ⟨fun p => Tray.Hom.congr_map (h.counit p), fun p => Tray.Hom.congr_map (h.coassoc p)⟩

lemma isTrayCoaction (h : IsCoaction (A := fun q => A q) (fun q => (u q).f))
    (k : IsCoaction (A := fun q => (A q).log.M) (fun q => (u q).map)) :
    IsTrayCoaction u :=
  ⟨fun p => Tray.Hom.ext (h.counit p) (k.counit p),
    fun p => Tray.Hom.ext (h.coassoc p) (k.coassoc p)⟩

lemma isTrayCoaction_dup (A : S.pt → Tray) : IsTrayCoaction (dupTray A) :=
  isTrayCoaction (isCoaction_dup (fun q => A q)) (isCoaction_dup (fun q => (A q).log.M))

end Site.G

open Site (G)

namespace TraySh
variable {S : Site} {T : Site}

section
variable (A : TraySh S)

lemma pd_coact_aux (p) (n : ℕ) (x : (A.stalk p).deg0) (hx : x ∈ (A.stalk p).J) :
    A.src.A.sheets.coact p ((A.stalk p).pd n x) =
      G.map (fun q => (A.stalk q).pd n) (A.src.A.sheets.coact p x) := by
  have h := (A.map_pd n).coact p ⟨x, hx⟩
  rw [show A.src.A.sheets.coact p x = _ from A.open_J.map_val.coact p ⟨x, hx⟩, G.map_map]
  exact h

def coact (p : S.pt) : (A.stalk p).Hom (G.tray A.stalk p) where
  toCDGA := A.cdga.coact p
  map_F := (A.open_F _).coact
  map_dpow n x hx := by
    rw [A.cdga.coact_deg0, A.cdga.coact_deg0]
    change G.trayD0 A.stalk p (A.src.A.sheets.coact p _) =
      (G.tray A.stalk p).pd n (G.trayD0 A.stalk p (A.src.A.sheets.coact p x))
    rw [G.tray_pd A.stalk n (A.open_J.coact hx), A.pd_coact_aux p n x hx]
  log := {
    map := A.mon.coactMulHom p
    comm := by
      intro m
      apply GA.Piece.ext
      rw [G.tray_α_val]
      exact (A.map_α.coact p m).symm
  }
  map_dlog := A.map_dlog.coact p

lemma coact_f (p) (x) : (A.coact p).f x = A.sheets.coact p x := rfl

lemma coact_map (p) (m) : (A.coact p).map m = A.mon.coact p m := rfl

lemma coact_f0 (p) (x) :
    (A.coact p).f0 x = G.trayD0 A.stalk p (A.src.A.sheets.coact p x) :=
  A.cdga.coact_deg0 p x

lemma isCoaction : G.IsTrayCoaction A.coact :=
  G.isTrayCoaction A.sheets.isCoaction_coact A.mon.isCoaction_coact

lemma map_iff_coact (B : TraySh T) (f : Geom T S)
    (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q)) :
    (f.pullSheets A.sheets).Map B.sheets (fun q => (u q).f) ∧
    (f.pullSheets A.mon).Map B.mon (fun q => (u q).map) ↔
    ∀ p, (B.coact p).comp (u p) =
      (G.overTray (A := A.stalk) f u p).comp (A.coact (f p)) := by
  rw [Geom.map_pull_iff_coact, Geom.map_pull_iff_coact]
  exact ⟨fun h p => Tray.Hom.ext (h.1 p) (h.2 p), fun h =>
    ⟨fun p => Tray.Hom.congr_f (h p), fun p => Tray.Hom.congr_map (h p)⟩⟩

end

section
variable {A : TraySh S} {B : TraySh T} {f : Geom T S}

lemma Map.coact (u : Map f A B) (p) :
    (B.coact p).comp (u.app p) =
      (G.overTray (A := A.stalk) f u.app p).comp (A.coact (f p)) :=
  (map_iff_coact A B f u.app).mp ⟨u.map, u.map_mon⟩ p

def Map.ofCoact (u : ∀ q, (A.stalk (f q)).Hom (B.stalk q))
    (h : ∀ p, (B.coact p).comp (u p) =
      (G.overTray (A := A.stalk) f u p).comp (A.coact (f p))) :
    Map f A B :=
  ⟨u, ((map_iff_coact ..).mpr h).1, ((map_iff_coact ..).mpr h).2⟩

variable {A' : TraySh S}

lemma Map.coact_vertical (u : A.Hom A') (p) :
    (A'.coact p).comp (u.app p) =
      (G.mapTray (A := A.stalk) u.app p).comp (A.coact p) := by
  erw [u.coact, G.overTray_id]
  rfl

def Map.ofCoactVertical (u : ∀ q, (A.stalk q).Hom (A'.stalk q))
    (h : ∀ p, (A'.coact p).comp (u p) = (G.mapTray u p).comp (A.coact p)) :
    A.Hom A' :=
  .ofCoact u (fun p => by rw [G.overTray_id]; exact h p)

end

/-! ## Construction by a coaction -/

variable {A : S.pt → Tray}

lemma good_pd_of_coact (a : Sheets (fun q => A q))
    (u : ∀ q, (A q).Hom (G.tray A q)) (h : a.coact = fun q x => (u q).f x)
    (n : ℕ) {W : S.Obj} (s : S.Fam (fun q => (A q).deg0) W)
    (hs : a.Good (fun q y => (s q y).val)) (hj : ∀ q y, s q y ∈ (A q).J) :
    a.Good (fun q y => ((A q).pd n (s q y)).val) := by
  rw [a.good_iff_coact, h] at hs ⊢
  intro q y
  have e : (u q).f0 (s q y) = G.trayD0 A q (G.germ s y) := GA.Piece.ext (hs q y)
  change ((u q).f0 _).val = _
  rw [(u q).map_dpow n (hj q y), e, G.tray_pd A n (G.pred_germ y hj)]
  rfl

section
variable (a : Sheets (fun q => A q)) (m : Sheets (fun q => (A q).log.M))
  (u : ∀ q, (A q).Hom (G.tray A q)) (h : a.coact = fun q x => (u q).f x)
  (k : m.coact = fun q x => (u q).map x)

@[implicit_reducible]
def ofCoactEq : TraySh S where
  stalk := A
  __ := CDGASh.ofCoactEq (A := G.trayBase A) a (fun q => (u q).toCDGA) h
  open_F _ := by
    change a.Open _
    rw [Sheets.open_iff_coact, h]
    exact fun q _ => (u q).map_F
  good_pd := good_pd_of_coact a u h
  mon := m
  mon_hasMul := {
    one := by rw [Sheets.global_iff_coact, k]; exact fun q => map_one (u q).map
    mul := by rw [Sheets.map₂_iff_coact, k]; exact fun q => map_mul (u q).map
  }
  map_α := by
    change m.Map a _
    rw [Sheets.map_iff_coact, h, k]
    intro q x
    change ((u q).f0 _).val = _
    rw [← (u q).comm, G.tray_α_val]
  map_dlog := by
    change m.Map a _
    rw [Sheets.map_iff_coact, h, k]
    exact fun q => (u q).map_dlog

lemma ofCoactEq_coact (p) : (ofCoactEq a m u h k).coact p = u p :=
  Tray.Hom.ext (congrFun (congrFun h p)) (congrFun (congrFun k p))

end

@[implicit_reducible]
def ofCoalgebra (u : ∀ q, (A q).Hom (G.tray A q))
    (h : G.IsTrayCoaction u) : TraySh S :=
  ofCoactEq (.ofCoalgebra _ h.f) (.ofCoalgebra _ h.map) u
    (Sheets.coact_ofCoalgebra ..) (Sheets.coact_ofCoalgebra ..)

lemma ofCoalgebra_coact (u : ∀ q, (A q).Hom (G.tray A q)) (h : G.IsTrayCoaction u) (p) :
    (ofCoalgebra u h).coact p = u p :=
  ofCoactEq_coact ..

end TraySh
end OAI.NumberTheory.Transcendence
