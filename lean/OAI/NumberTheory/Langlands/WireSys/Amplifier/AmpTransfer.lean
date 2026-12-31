module

public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.WireSys.UL

/-!
# Transfer along an ambient ultralimit

Suppose `A` is an amplifier between smaller wire systems,
`read` embeds a new target in a power (ultralimit) of the old target;
and we're given the new base embedding `core`.

Assume

* each predicate on the new source is read (via core) as represented by
  source predicates in the old system;
* and that some candidate for the close operation is always read
  as the close operation computed on such representatives.

Then we obtain the corresponding amplifier between new systems. The proof
simply checks each required identity by reading in the ambient power.
-/

public section
namespace OAI.NumberTheory.Langlands.WireSys.Amplifier
open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} {B : ChartBook S} {K : PackOn B N}
  {P Q P' Q' M : WireSys N}
  {I : Type*} {U : UFrame I}

theorem transfer (A : P.Amplifier K Q) (L : UL U (fun _ => Q) M)
    (read : Q'.Emb M) (core : P'.Emb Q')
    (c : ∀ i {X}, P'.pred (K.bat i ⊗ₒ X) → Q'.pred X)
    (raw : ∀ {X} (p : P'.pred X), ∃ x : I → P.pred X,
      read (core p) = L.cls (fun j => A.base (x j)))
    (ok : ∀ {X} (i) (p : P'.pred (K.bat i ⊗ₒ X)) (x : I → P.pred _),
      read (core p) = L.cls (fun j => A.base (x j)) →
      read (c i p) = L.cls (fun j => A.close i (x j))) :
    ∃ A' : P'.Amplifier K Q', A'.base = core ∧ ∀ {X} i p, A'.close (X := X) i p = c i p := by
  have small : K.Small P'.mass := by
    intro i
    rw [core.mass_eq, read.mass_eq]
    have h := (A.base.mass_eq _).symm.trans (A.small i)
    exact (tendsto_nhds_unique (L.tendsto_mass _) tendsto_const_nhds).trans h
  let hide (i) : (P'.spectate _ (small i)).Emb Q' :=
    { app := c i
      app_bot {_} := by
        apply read.injective
        rw [ok i _ (fun _ => ⊥) (by simp)]
        simp
      app_top {_} := by
        apply read.injective
        rw [ok i _ (fun _ => ⊤) (by simp)]
        simp
      app_sup p q := by
        obtain ⟨x, hx⟩ := raw p
        obtain ⟨y, hy⟩ := raw q
        apply read.injective
        rw [read.app_sup, ok i p x hx, ok i q y hy,
          ok i _ (fun j => x j ⊔ y j) (by simp [hx, hy])]
        simp
      app_inf p q := by
        obtain ⟨x, hx⟩ := raw p
        obtain ⟨y, hy⟩ := raw q
        apply read.injective
        rw [read.app_inf, ok i p x hx, ok i q y hy,
          ok i _ (fun j => x j ⊓ y j) (by simp [hx, hy])]
        simp
      app_map f p := by
        change c i (P'.map (K.bat i ◁ₐ f) _) = _
        obtain ⟨x, hx⟩ := raw p
        apply read.injective
        rw [read.app_map, ok i p x hx,
          ok i _ (fun j => P.map (_ ◁ₐ f) (x j)) (by simp [hx])]
        simp
      app_pre f p := by
        change c i (P'.pre (K.bat i ◁ₐ f) _) = _
        obtain ⟨x, hx⟩ := raw p
        apply read.injective
        rw [read.app_pre, ok i p x hx,
          ok i _ (fun j => P.pre (_ ◁ₐ f) (x j)) (by simp [hx])]
        simp
      app_cyl Y _ p := by
        change c i (P'.ten.cyl12 Y p) = _
        obtain ⟨x, hx⟩ := raw p
        apply read.injective
        rw [read.app_cyl, ok i p x hx, ok i _ (fun j => P.ten.cyl12 Y (x j))
          (by simp [TensorPP.cyl12, hx])]
        simp
      rk_app p := by
        obtain ⟨x, hx⟩ := raw p
        rw [← read.rk_app, ok i p x hx]
        change _ = rk (show P'.pred _ from p)
        rw [← core.rk_app, ← read.rk_app, hx]
        refine tendsto_nhds_unique (L.tendsto_rk _) ?_
        exact (L.tendsto_rk _).congr (fun j => by simp) }
  refine ⟨⟨small, core, hide, ?_, ?_⟩, rfl, fun i p => rfl⟩
  · intro i j k h X p
    change c k _ = c j _
    obtain ⟨x, hx⟩ := raw p
    apply read.injective
    rw [ok j p x hx, ok k _ (fun t => K.install P h (x t)) (by simp [PackOn.install, hx])]
    simp
  · intro i X p
    change c i _ = _
    obtain ⟨x, hx⟩ := raw p
    apply read.injective
    rw [hx, ok i _ (fun t => P.ten.lcyl _ (x t)) (by simp [hx])]
    simp

end OAI.NumberTheory.Langlands.WireSys.Amplifier
