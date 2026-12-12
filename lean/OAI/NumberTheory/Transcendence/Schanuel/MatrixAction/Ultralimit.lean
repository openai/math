module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Intertwining

/-!
# Algebraic properties of the limiting action

Rack is the ThermalSystem-scale state room carrying labels and a ghost.
Lift to the ancient limit to get the rooms for matrix actions, and define
the operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q]
  {R : Type} [Alphabet R]

open Broadcast.Late
local notation "U" => (Filter.hyperfilter ℕ : Filter ℕ)

abbrev Room (X Q : Type) [Alphabet X] [Alphabet Q] :=
  D.B.Late (D.B.old X ◇ D.B.young Q)

/-- The rack as a broadcast room (pre-ancient). -/
def project : D.Rack X Q ≃ D.B (X × Q) where
  toFun a := D.tr.early.symm (run (D.P.zip X Q) a)
  invFun b := run (invG (D.P.zip X Q)) (D.tr.early b)
  left_inv a := by dsimp only; rw [Equiv.apply_symm_apply, run_inv]
  right_inv b := by dsimp only; rw [run_inv', Equiv.symm_apply_apply]

lemma dist_project (a b : D.Rack X Q) :
    dist (D.project a) (D.project b) = dist a b * D.amp := by
  change dist (D.tr.early.symm _) (D.tr.early.symm _) = _
  rw [D.tr.toLink.dist_early_symm, dist_run, amp]

lemma wMap_project : WMap (D.project (X := X) (Q := Q)) :=
  D.tr.toLink.wMap_early_symm.comp (PreservesInterpolation.wMap_run _)

lemma wMap_back : WMap (D.project (X := X) (Q := Q)).symm :=
  (PreservesInterpolation.wMap_run _).comp D.tr.wMap_early

lemma early_project (a : D.Rack X Q) :
    D.tr.early (D.project a) = run (D.P.zip X Q) a :=
  Equiv.apply_symm_apply ..

lemma project_imageOf (Q : Type) [Alphabet Q] (x : D.E (D.P.block X)) (t : ℝ) :
    D.project (D.imageOf Q x t) = D.tr.early.symm x ⊠ D.B.ghz Q t t := by
  apply D.tr.early.injective
  rw [early_project, imageOf, D.tr.early_pack, D.tr.early_ghz Q le_rfl, Equiv.apply_symm_apply]

/-- Render a room point as a sequence of rack points. -/
def Renders (u : ℕ → D.Rack X Q) (a : D.Room X Q) : Prop :=
  Lim (fun n => D.project (u n)) a

lemma renders_via {u : ℕ → D.B (X × Q)} {a : D.Room X Q} (h : Lim u a) :
    D.Renders (fun n => D.project.symm (u n)) a :=
  h.congr (.of_forall fun _ => (D.project.apply_symm_apply _).symm)

lemma renders (a : D.Room X Q) : ∃ u, D.Renders u a :=
  ⟨_, D.renders_via (lim_rep a)⟩

namespace Renders

variable {D} {u v : ℕ → D.Rack X Q} {a b : D.Room X Q}

lemma congr (h : D.Renders u a) (h' : ∀ᶠ n in U, u n = v n) : D.Renders v a :=
  Lim.congr h (h'.mono fun _ => congrArg D.project)

lemma unique (h : D.Renders u a) (h' : D.Renders u b) : a = b :=
  Lim.unique h h'

lemma dst (h : D.Renders u a) (h' : D.Renders v b) :
    Tendsto (fun n => dist (u n) (v n) * D.amp) U (𝓝 (dist a b)) :=
  (Lim.dist h h').congr (fun _ => D.dist_project ..)

end Renders

def black (X Q : Type) [Alphabet X] [Alphabet Q] (n : ℕ) : D.Rack X Q :=
  D.imageOf Q (D.P.ghz D.E X (-(n : ℝ)) 0) 0

lemma project_black (X Q : Type) [Alphabet X] [Alphabet Q] (n : ℕ) :
    D.project (D.black X Q n) = (D.B.old X ◇ D.B.young Q).base n := by
  rw [black,project_imageOf, ← D.tr.early_ghz X (neg_nonpos.mpr <| Nat.cast_nonneg n),
    Equiv.symm_apply_apply]

lemma lift_rack (f : D.Rack X Q → D.Rack Y R) (hi : Isometry f) (hw : WMap f)
    (hb : ∃ C, ∀ n, dist (f (D.black X Q n)) (D.black Y R n) * D.amp ≤ C) :
    ∃ g : D.Room X Q → D.Room Y R, Isometry g ∧ WMap g ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => f (u n)) (g a) := by
  let F := fun x => D.project (f (D.project.symm x))
  have e (x) : F (D.project x) = D.project (f x) := by
    unfold F
    rw [Equiv.symm_apply_apply]
  have Fi : Isometry F := by
    apply Isometry.of_dist_eq
    rintro x y
    obtain ⟨x,rfl⟩ := D.project.surjective x
    obtain ⟨y,rfl⟩ := D.project.surjective y
    rw [e,e,dist_project,dist_project,hi.dist_eq]
  have Fw : WMap F := D.wMap_project.comp (hw.comp D.wMap_back)
  obtain ⟨C,hC⟩ := hb
  have Fb (n) :
      dist (F ((D.B.old X ◇ D.B.young Q).base n)) ((D.B.old Y ◇ D.B.young R).base n) ≤ C := by
    rw [← project_black, ← project_black, e, dist_project]
    exact hC n
  obtain ⟨g,gi,gw,gl⟩ := Broadcast.Late.lift (D.B.old X ◇ D.B.young Q)
    (D.B.old Y ◇ D.B.young R) (fun _ => F) (fun _ => Fi) (fun _ => Fw)
    ⟨C, .of_forall Fb⟩
  exact ⟨g,gi,gw,fun u _ h => (gl h).congr (.of_forall fun n => e (u n))⟩

/-! ## Screen -/

def screen (Q : Type) [Alphabet Q] (x : D.A X) (t : ℝ) : D.Room X Q :=
  D.tr.put x ⊠ D.B.still (D.B.ghz Q t t)

lemma dist_screen_sq (Q : Type) [Alphabet Q] (x y : D.A X) (t u : ℝ) :
    dist (D.screen Q x t) (D.screen Q y u) ^ 2 =
      dist x y ^ 2 + 2 * (t - u)^2 * width Q := by
  rw [screen,screen,sq_pack,D.tr.toLimitEmbedding.dist_put,D.B.dist_still,
    D.B.dist_ghz_sq Q le_rfl le_rfl]
  ring

lemma w_screen (X Q : Type) [Alphabet X] [Alphabet Q] (t : ℝ) :
    WMap (fun x : D.A X => D.screen Q x t) :=
  (wMap_snoc _).comp D.tr.wMap_put

/-- Representation at classical registers. -/
def Depicts (u : ℕ → D.E (D.P.block X)) (x : D.A X) : Prop :=
  Lim (fun n => D.tr.early.symm (u n)) (D.tr.put x)

lemma depicts (x : D.A X) : ∃ u, D.Depicts u x := by
  use fun n => D.tr.early ((D.tr.put x).rep n)
  exact (Broadcast.Late.lim_rep _).congr (.of_forall fun _ =>
    (D.tr.early.symm_apply_apply _).symm)

lemma depicts_anchor (X : Type) [Alphabet X] (t : ℝ) :
    D.Depicts (fun n => D.P.ghz D.E X (-n) t) (D.A.anchor X t) := by
  rw [Depicts,D.tr.put_anchor]
  refine (D.B.lim_anc X t).congr ?_
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  rw [← D.tr.early_ghz X hn, Equiv.symm_apply_apply]

lemma depicts_flick (n : ℕ)
    {u : ℕ → D.E (D.P.block (X × Y))} {x : D.A (X × Y)} (h : D.Depicts u x) :
    ∃ b : D.P.block X ⇝ D.P.block X,
      D.Depicts (fun j => run (invG (D.P.zip X Y) ⨟ b ⨷ idG ⨟ D.P.zip X Y) (u j))
        (D.A.flipPair n x) := by
  obtain ⟨b,hb⟩ := D.tr.lim_flipPair X n
  use b
  refine (hb Y x _ h).congr (.of_forall fun j => ?_)
  rw [Broadcast.Link.act, Equiv.apply_symm_apply]

namespace Depicts

variable {D} {u : ℕ → D.E (D.P.block X)} {x : D.A X}

lemma image (h : D.Depicts u x) (Q : Type) [Alphabet Q] (t : ℝ) :
    D.Renders (fun n => D.imageOf Q (u n) t) (D.screen Q x t) :=
  (Lim.pack h (D.B.lim_still _)).congr
    (.of_forall fun _ => (D.project_imageOf ..).symm)

lemma embed (h : D.Depicts u x) (e : X ≃ Y) :
    D.Depicts (fun n => run (D.P.embed e) (u n)) (run e x) := by
  rw [Depicts,D.tr.put_run]
  refine (Lim.run h (D.B.oldPerm e)).congr (.of_forall fun n => ?_)
  rw [Broadcast.e_oldPerm]
  apply D.tr.early.injective
  rw [D.tr.early_run, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma zip (h : D.Depicts u x)
    {v : ℕ → D.E (D.P.block Y)} {y : D.A Y} (h' : D.Depicts v y) :
    D.Depicts (fun n => run (D.P.zip X Y) (u n ⊠ v n)) (x ⊠ y) := by
  rw [Depicts,D.tr.put_pack]
  refine ((Lim.pack h h').run _).congr (.of_forall fun n => ?_)
  rw [Broadcast.e_oldZip]
  change run idG _ = _
  rw [run_id]
  apply D.tr.early.injective
  rw [D.tr.early_pack, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Depicts

/-! ## Extra ghost -/

section

variable (R : Type) [Alphabet R]

lemma exists_pad (t : ℝ) :
    ∃ f : D.Room X Q → D.Room X (Q × R), Isometry f ∧ WMap f ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => D.caddy R (u n) t) (f a) := by
  apply D.lift_rack (fun x => D.caddy R x t) (D.isometry_caddy R t) (D.wMap_caddy R t)
  refine ⟨√(2*t^2*width R), fun n => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [black,black,← caddy_imageOf,dist_caddy_sq]
  simp

def pad (a : D.Room X Q) (t : ℝ) : D.Room X (Q × R) :=
  (D.exists_pad R t).choose a

lemma w_pad (t : ℝ) : WMap (fun a : D.Room X Q => D.pad R a t) :=
  (D.exists_pad R t).choose_spec.2.1

lemma Renders.pad {D} {u : ℕ → Rack D X Q} {a : D.Room X Q} (h : D.Renders u a) (t : ℝ) :
    D.Renders (fun n => D.caddy R (u n) t) (D.pad R a t) :=
  (D.exists_pad R t).choose_spec.2.2 h

lemma dist_pad_sq (a b : D.Room X Q) (t u : ℝ) :
    dist (D.pad R a t) (D.pad R b u) ^ 2 =
      dist a b ^ 2 + 2 * (t - u)^2 * width R := by
  obtain ⟨_,ha⟩ := D.renders a
  obtain ⟨_,hb⟩ := D.renders b
  exact tendsto_nhds_unique (((ha.pad R t).dst (hb.pad R u)).pow 2) <|
    (((ha.dst hb).pow 2).add_const _).congr fun _ => (D.dist_caddy_sq ..).symm

lemma pad_screen (Q : Type) [Alphabet Q] (x : D.A X) (t : ℝ) :
    D.pad R (D.screen Q x t) t = D.screen (Q × R) x t := by
  obtain ⟨_,hx⟩ := D.depicts x
  exact (((hx.image Q t).pad R t).congr
    (.of_forall fun _ => D.caddy_imageOf ..)).unique (hx.image (Q × R) t)

end

/-! ## Acting -/

variable [Fintype Q] [DecidableEq Q]

lemma exists_turn (g : X → ComplexGL Q) :
    ∃ f : D.Room X Q → D.Room X Q, Isometry f ∧ WMap f ∧
      ∀ ⦃u a⦄, D.Renders u a → D.Renders (fun n => run (D.gate g) (u n)) (f a) := by
  apply D.lift_rack (run (D.gate g)) (isometry_run _) (PreservesInterpolation.wMap_run _)
  obtain ⟨C,h⟩ := D.invoice_bound g
  exact ⟨C, fun n => h (neg_nonpos.mpr <| Nat.cast_nonneg n)⟩

def turn (g : X → ComplexGL Q) : D.Room X Q → D.Room X Q :=
  (D.exists_turn g).choose

lemma isometry_turn (g : X → ComplexGL Q) : Isometry (D.turn g) :=
  (D.exists_turn g).choose_spec.1

lemma w_turn (g : X → ComplexGL Q) : WMap (D.turn g) :=
  (D.exists_turn g).choose_spec.2.1

lemma Renders.turn {D} {u : ℕ → Rack D X Q} {a : D.Room X Q}
    (h : D.Renders u a) (g : X → ComplexGL Q) :
    D.Renders (fun n => run (D.gate g) (u n)) (D.turn g a) :=
  (D.exists_turn g).choose_spec.2.2 h

lemma turn_one (a : D.Room X Q) : D.turn 1 a = a := by
  obtain ⟨_,h⟩ := D.renders a
  exact (h.turn 1).unique (h.congr (.of_forall fun _ => by rw [gate,D.P.gateIso_one,run_id]))

lemma turn_mul (g h : X → ComplexGL Q) (a : D.Room X Q) :
    D.turn (g*h) a = D.turn g (D.turn h a) := by
  obtain ⟨_,ha⟩ := D.renders a
  exact ((ha.turn (g*h)).congr (.of_forall fun _ => D.run_gate_mul ..)).unique
    ((ha.turn h).turn g)

lemma turn_perm (f : X → Equiv.Perm Q) (a : D.Room X Q) :
    D.turn (fun p => perm (f p)) a = run (D.B.keyG f) a := by
  obtain ⟨_,h⟩ := D.renders a
  apply (h.turn _).unique
  refine (Lim.run h _).congr (.of_forall fun n => ?_)
  apply D.tr.early.injective
  rw [Broadcast.e_keyG, D.tr.early_run, early_project, early_project]
  exact (D.P.gate_byKey D.te f).act _

lemma pad_turn (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : D.Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    D.pad R (D.turn g a) t = D.turn (fun x => (g x).kronecker 1) (D.pad R a t) := by
  obtain ⟨_,h⟩ := D.renders a
  exact (((h.turn g).pad R t).congr (.of_forall fun _ => D.caddy_run ..)).unique
    ((h.pad R t).turn _)

/-! ## Bill coherence -/

def bill (x : D.A X) (t : ℝ) (g : X → ComplexGL Q) : ℝ :=
  dist (D.turn g (D.screen Q x t)) (D.screen Q x t)

lemma Depicts.invoice_limit {D : Construction}
    {u : ℕ → D.E (D.P.block X)} {x : D.A X}
    (h : D.Depicts u x) (t : ℝ) (g : X → ComplexGL Q) :
    Tendsto (fun n => D.invoice (u n) t g) U (𝓝 (D.bill x t g)) :=
  ((h.image Q t).turn g).dst (h.image Q t)

variable [Fintype R] [DecidableEq R]

lemma bill_run (e : X ≃ Y) (x : D.A X) (t : ℝ) (g : Y → ComplexGL Q) :
    D.bill (run e x) t g = D.bill x t (g ∘ e) := by
  obtain ⟨_,h⟩ := D.depicts x
  exact tendsto_nhds_unique (((h.embed e).invoice_limit t g).congr <|
    fun _ => D.invoice_embed ..) (h.invoice_limit ..)

lemma bill_wire (e : Q ≃ R) (x : D.A X) (t : ℝ) (g : X → ComplexGL Q) :
    D.bill x t (fun a => wire e (g a)) = D.bill x t g := by
  obtain ⟨_,h⟩ := D.depicts x
  exact tendsto_nhds_unique ((h.invoice_limit t (fun a => wire e (g a))).congr <|
    fun _ => D.invoice_wire e _ t g) (h.invoice_limit ..)

lemma bill_spectator (x : D.A X) (y : D.A Y) (t : ℝ) (g : X → ComplexGL Q) :
    D.bill (x ⊠ y) t (fun p => g p.1) = D.bill x t g := by
  obtain ⟨_,h⟩ := D.depicts x
  obtain ⟨_,h'⟩ := D.depicts y
  exact tendsto_nhds_unique (((h.zip h').invoice_limit t (fun p => g p.1)).congr <|
    fun _ => D.invoice_spectator _ _ t g) (h.invoice_limit ..)

lemma bill_pack_sq (x : D.A X) (y : D.A Y) (t : ℝ) (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    D.bill (x ⊠ y) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      D.bill x t g ^ 2 + D.bill y t h ^ 2 := by
  obtain ⟨_,hx⟩ := D.depicts x
  obtain ⟨_,hy⟩ := D.depicts y
  have i := ((hx.zip hy).invoice_limit t (fun p => (g p.1).kronecker (h p.2))).pow 2
  exact tendsto_nhds_unique (i.congr <| fun _ => D.invoice_duo _ _ t g h)
    (((hx.invoice_limit t g).pow 2).add ((hy.invoice_limit t h).pow 2))

lemma bill_flipPair (n : ℕ) (x : D.A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    D.bill (D.A.flipPair n x) t (fun p => g p.2) = D.bill x t (fun p => g p.2) := by
  obtain ⟨_,h⟩ := D.depicts x
  obtain ⟨b,h'⟩ := D.depicts_flick n h
  exact tendsto_nhds_unique ((h'.invoice_limit t (fun p => g p.2)).congr <|
    fun _ => D.invoice_flick b _ t g) (h.invoice_limit ..)

lemma bill_anchor_uni (t : ℝ) {g : X → ComplexGL Q} (hg : ∀ a, Uni (g a)) :
    D.bill (D.A.anchor X t) t g = 0 := by
  refine tendsto_nhds_unique ((D.depicts_anchor X t).invoice_limit t g) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  rw [invoice, D.gate_uni hn hg, dist_self, zero_mul]

lemma bill_anchor_wave_sq [Fintype X] (t : ℝ) (d : X → Q → ℂ) :
    D.bill (D.A.anchor X t) t (fun a => wave (d a)) ^ 2 =
      driftSq D.P.k (fun a q => (d a q).re) := by
  refine tendsto_nhds_unique (((D.depicts_anchor X t).invoice_limit t (fun a => wave (d a))).pow 2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [Broadcast.eventually_bottom t] with n hn
  exact (D.invoice_wave hn d).symm

lemma pad_bill_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : D.A X) (u t : ℝ) (g : X → ComplexGL R) :
    dist (D.turn (fun a => (1 : ComplexGL Q).kronecker (g a)) (D.pad R (D.screen Q x u) t))
      (D.pad R (D.screen Q x u) t) = D.bill x t g := by
  obtain ⟨_,hx⟩ := D.depicts x
  have h := (hx.image Q u).pad R t
  have i := (h.turn (fun a => (1 : ComplexGL Q).kronecker (g a))).dst h
  exact tendsto_nhds_unique (i.congr (fun _ => D.charge_right Q _ u t g)) (hx.invoice_limit t g)

lemma thermal (x : D.A X) {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let b := D.pad (Fin 2) (D.screen Quart x u) t
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    dist (D.turn (fun _ => additive h (Real.exp (-a * D.P.k))) b) b ≤
      D.C * Real.exp (-a / D.C) := by
  intro _ h
  obtain ⟨_,hx⟩ := D.depicts x
  have hb := (hx.image Quart u).pad (Fin 2) t
  apply le_of_tendsto' ((hb.turn (fun _ => additive h (Real.exp (-a * D.P.k)))).dst hb)
  exact fun _ => D.charge_flame _ hu ht ha hp hi

end MatrixAction.Construction
end OAI.NumberTheory.Transcendence.Schanuel
