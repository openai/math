module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.StorageTransport
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Lifting specializations across amplifiers

Compatibility with moving battery positions expressed using
`Amplifier.Dances`. The target amplifier need not be full or exhaust the
target store.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac

variable {N : Ac} [Tensor N] {S T : Store} {B : ChartBook S}
  {K : PackOn B N} {P Q R L : WireSys N}
  {A : P.Amplifier K Q} (h : A.Full)
  (D : R.Amplifier K L) (f : P.Spec R)

/-- Compatibility of storage and an amplifier. -/
structure Dances (D : R.Amplifier K L) (ρ : S.Hom T) (V : ∀ X, Storage T (L.pred X)) : Prop where
  support {X} (i) (p : R.pred (K.bat i ⊗ₒ X)) :
    (V X).Supports (ρ.region (B.loc i)) (D.close i p)
  equiv {m i j} (hm : B.Sends m i j) {X} (p : R.pred (K.bat i ⊗ₒ X)) :
    (V X).move (ρ.move m) (D.close i p) = D.close j (K.relocate R hm p)

variable {X Y : N}

private theorem sp_iso (e : IsoA X Y) (p : P.pred X) :
    f.sp (P.map e.hom p) = R.map e.hom (f.sp p) := by
  refine le_antisymm ?_ (f.inc _ le_rfl)
  rw [← R.toPP.map_inv_le_iff e, R.toPP.map_inv_hom]
  exact f.inc _ (P.toPP.map_inv_hom e p).le

private theorem sp_lcyl (Y : N) (p : P.pred X) :
    f.sp (P.ten.lcyl Y p) = R.ten.lcyl Y (f.sp p) := by
  simp only [TensorPP.lcyl, sp_iso, Spec.sp_cyl]

theorem close_le_close {i} (p q : R.pred (K.bat i ⊗ₒ X)) :
    D.close i p ≤ D.close i q ↔ p ≤ q :=
  (D.hide i).app_le_app

include h in
theorem exists_liftSpec :
    ∃ g : Q.Spec L, ∀ (i : B.Chart) {X} (p : P.pred (K.bat i ⊗ₒ X)),
      g.sp (A.close i p) = D.close i (f.sp p) := by
  have aux (X : N) {i j k} (s : B.Split i j k) (p : P.pred (K.bat j ⊗ₒ X)) :
      D.close k (f.sp (K.install P s p)) = D.close j (f.sp p) := by
    rw [PackOn.install, sp_iso, sp_lcyl]
    exact D.close_install s _
  choose g e using fun X =>
    exists_desc h (fun i p => D.close i (f.sp p)) (@aux X)
  refine ⟨{
    sp := fun {X} => g X
    sp_top := by intro X; rw [← A.close_top B.empty, e, f.sp_top, close_top]
    sp_bot := by intro X; rw [← A.close_bot B.empty, e, f.sp_bot, close_bot]
    inc := by
      intro X Y a p q hp
      obtain ⟨i, ⟨p', rfl⟩, q', rfl⟩ := ((h.eventually_close p).and (h.eventually_close q)).exists
      rw [← close_map, close_le_close] at hp
      rw [e, e, ← close_map, close_le_close]
      exact f.inc _ hp
    rk_sp := by
      intro X p
      obtain ⟨i, p, rfl⟩ := h p
      rw [e, rk_close, Spec.rk_sp, rk_close]
    sp_cyl := by
      intro Y X p
      obtain ⟨i, p, rfl⟩ := h p
      rw [← close_cyl12, e, e, ← close_cyl12]
      simp only [TensorPP.cyl12, sp_iso, Spec.sp_cyl]
  }, fun i _ p => e _ i p⟩

include h

/-- Lift a specialization by amplification. -/
def Full.liftSpec : Q.Spec L := (exists_liftSpec h D f).choose

@[simp]
theorem liftSpec_close (i) (p : P.pred (K.bat i ⊗ₒ X)) :
    (h.liftSpec D f).sp (A.close i p) = D.close i (f.sp p) :=
  (exists_liftSpec h D f).choose_spec i p

@[simp]
theorem liftSpec_base (p : P.pred X) :
    (h.liftSpec D f).sp (A.base p) = D.base (f.sp p) := by
  rw [← close_lcyl _ B.empty, liftSpec_close, sp_lcyl, close_lcyl]

section

variable (e : P.Emb R)

/-- Lift an embedding by amplification. -/
def Full.liftEmb : Q.Emb L where
  app := (h.liftSpec D e.spec).sp
  app_top := (h.liftSpec D e.spec).sp_top
  app_bot := (h.liftSpec D e.spec).sp_bot
  app_inf p q := by
    obtain ⟨i, ⟨p', rfl⟩, q', rfl⟩ := ((h.eventually_close p).and (h.eventually_close q)).exists
    rw [← close_inf]
    simp only [liftSpec_close, Emb.spec_sp, RawPP.Hom.app_inf]
    rw [close_inf]
  app_sup p q := by
    obtain ⟨i, ⟨p', rfl⟩, q', rfl⟩ := ((h.eventually_close p).and (h.eventually_close q)).exists
    rw [← close_sup]
    simp only [liftSpec_close, Emb.spec_sp, RawPP.Hom.app_sup]
    rw [close_sup]
  app_map a p := by
    obtain ⟨i, p, rfl⟩ := h p
    rw [← close_map, liftSpec_close, liftSpec_close, Emb.spec_sp,
      Emb.spec_sp, e.app_map, close_map]
  app_pre a p := by
    obtain ⟨i, p, rfl⟩ := h p
    rw [← close_pre, liftSpec_close, liftSpec_close, Emb.spec_sp,
      Emb.spec_sp, e.app_pre, close_pre]
  rk_app := (h.liftSpec D e.spec).rk_sp
  app_cyl := (h.liftSpec D e.spec).sp_cyl

@[simp]
theorem liftEmb_close (i) (p : P.pred (K.bat i ⊗ₒ X)) :
    h.liftEmb D e (A.close i p) = D.close i (e p) :=
  liftSpec_close h D e.spec i p

@[simp]
theorem liftEmb_base (p : P.pred X) :
    h.liftEmb D e (A.base p) = D.base (e p) :=
  liftSpec_base h D e.spec p

end

variable {D} {ρ : S.Hom T} {V : ∀ X, Storage T (L.pred X)}
  {U : ∀ X, Storage S (Q.pred X)}
  (hA : A.Dances (.id S) U) (hD : D.Dances ρ V)

include hA hD

theorem liftSpec_move (m) (p : Q.pred X) :
    (h.liftSpec D f).sp ((U X).move m p) =
      (V X).move (ρ.move m) ((h.liftSpec D f).sp p) := by
  obtain ⟨i, p, rfl⟩ := h p
  obtain ⟨j, hm⟩ := B.exists_sends m i
  have e : (U X).move m (A.close i p) = _ := hA.equiv hm p
  rw [e, liftSpec_close, liftSpec_close, hD.equiv hm]
  exact congrArg _ (sp_iso f ((tRight X).iso (K.ren hm)) p)

theorem liftSpec_support {r} {p : Q.pred X} (hp : (U X).Supports r p) :
    (V X).Supports (ρ.region r) ((h.liftSpec D f).sp p) := by
  apply ρ.supports hp _ (fun m => liftSpec_move h f hA hD m p)
  obtain ⟨i, p, rfl⟩ := h p
  rw [liftSpec_close]
  exact (hD.support i _).mono (ρ.mono le_top)

end OAI.NumberTheory.Langlands.WireSys.Amplifier
