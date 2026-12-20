module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Charge
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Price
public import OAI.NumberTheory.EllipticRank.Rebase.Replace

/-!
# Rectangular Helm bound

Enhance OAI.NumberTheory.EllipticRank.Rebase.Replace: each individual column has
negligible charge increment, by replacing at the exhausted cart position.
Hence so does the whole row by diminishing increments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open ScaleSeq SaleRow

variable {n : ℕ}

section

variable {G : Scale} {κ : Sig G} {C : HX G κ}
  {X Y Z : C.Obj} {V : X.Sub} {W : Z.Sub}

private theorem columns_inside (f : Fin (n+1) → (X ⟶ₕ Z)) (h : ∀ i, (f i).image V ≤ W) :
    (stripe f).image (cut n V) ≤ W := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change ((f 0).copair (stripe (fun i => f i.succ))).image (V.prod (cut n V)) ≤ W
    rw [Hom.image_le_iff]
    intro x hx
    obtain ⟨a,b⟩ := Sub.mem_prod.mp hx
    rw [Hom.copair_apply]
    exact W.add_mem (Hom.map_mem (h 0) a) (Hom.map_mem (ih _ (fun _ => h _)) b)

private theorem both_inside {U : Y.Sub} {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z}
    (h : f.image V ≤ W) (e : g.image U = W) :
    (f.copair g).image (V.prod U) = W := by
  subst W
  apply le_antisymm
  · rw [Hom.image_le_iff]
    intro a b
    obtain ⟨x,y⟩ := Sub.mem_prod.mp b
    rw [Hom.copair_apply]
    exact (g.image U).add_mem (Hom.map_mem h x) (g.mem_image_of_mem y)
  · intro _ z m
    obtain ⟨y,u,rfl⟩ := Hom.mem_image.mp m
    exact Hom.mem_image.mpr ⟨El.pair 0 y, by simp [u], by simp⟩

end

namespace Plates
variable (z : Plates true)

theorem zips_flat {w} {U : z.C.Zone w} (h : z.height U = 0) (n : ℕ) :
    z.height (zips U n) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    calc
      _ = z.height U + z.height (zips U n) := z.Q.ht_prod ..
      _ = 0 := by rw [h,ih,add_zero]

variable [Rooted z] [z.G.Small Quota] {c : Quote} {f : z.Cart}

theorem increment_le_replace (hs : z.Live c.s) (hy : z.Wide c.y)
    {i : Quota} (e : f i = 0) (A) :
    z.increment (z.emitCart c f) (z.restrict ⊥ c.s.mu) (z.column c.s c.x A) ≤
      z.costCart c (z.replace f i A) ⊥ - z.costCart c f ⊥ := by
  have sur := z.total_columns (z.emitCart_surj _ f hs hy) (z.column c.s c.x A)
  let g := z.replace f i A
  have on : (z.emitCart c g).comp
      ((Hom.single _ i).pair 0) = z.column c.s c.x A := by
    have k := z.emitCart_one c (z.replace f i A) i
    rw [z.replace_self] at k
    ext x
    simpa [g,row,toll,column] using Hom.congr k (x.pair 0)
  have off := z.emitCart_replace hs e A
  have k := z.charge_spell (g := z.emitCart c g)
    (.add (.comp (.pair (.single _ i) (.zero ..)) (.fst ..))
      (.comp (plugSpell _ _ i) (.snd ..)))
    (by ext x; simp [← on, ← off, g]) sur (z.restrict ⊥ c.s.mu)
  refine (sub_le_sub k (le_refl (z.charge (z.emitCart c f) (z.restrict ⊥ c.s.mu)))).trans ?_
  rw [charge,charge,sub_sub_sub_cancel_right]
  exact le_rfl

def incrementN (c : Quote) (f : z.Cart) (A : Fin (n+1) → z.branch) :=
  z.increment (z.emitCart c f) (z.restrict ⊥ c.s.mu) (stripe (fun i => z.column c.s c.x (A i)))

theorem incrementN_sat (hs : z.Live c.s) (hy : z.Wide c.y)
    (sat : z.Saturated c f) {A : Fin (n+1) → z.branch} (a : ∀ i, z.Buys c (A i)) :
    (z.incrementN c f A).val ≤ₐ[Ej 12] 0 := by
  obtain ⟨_,j,e,k⟩ := sat
  refine z.increment_stripe (z.emitCart_surj _ _ hs hy) _ _ ?_
  intro i
  rtrop only [z.increment_le_replace hs hy e (A i),k _ (a i),congrArg Scale.v (Rooted.mid (z := z))]

end Plates

namespace Span
variable {z : Plates true} (b : Span z)

/-- Inside the upper end of a span: row inputs reduced to zero output. -/
def helmN (c : Quote) (A : Fin (n+1) → z.branch) :=
  (z.rowN c.s c.x c.y A).preimage (z.restrict b.L c.s.mu) ⊓
    (cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)

variable [Rooted z] [z.G.Small Quota] {c : Quote} {A : Fin (n+1) → z.branch}

theorem helmN_cart (hs : z.Live c.s) (hx : z.Width c.x) (hy : z.Wide c.y)
    (f : z.Cart) (a : ∀ i, z.CheapB (A i)) :
    z.height (b.helmN c A).zone ≤
      z.costCart c f b.L - z.costCart c f b.U + z.incrementN c f A := by
  let g := (stripe (fun i => z.column c.s c.x (A i))).copair (z.emitCart c f)
  refine le_trans ?_ (z.charge_difference (g := g)
    (.pair (.zero ..) (.id _)) (by ext; simp [g])
    (z.emitCart_surj _ _ hs hy) (z.restrict_mono bot_le _) _)
  let B := (cut n (z.restrict b.U c.x)).prod (z.restrict b.U c.y)
  have im : (z.rowN c.s c.x c.y A).image B = z.restrict b.U c.s.mu := by
    refine both_inside (columns_inside _ ?_) (b.syncU.ev_eq hs hy.width (by trop))
    intro i
    rw [Hom.image_le_iff]
    intro x m
    rw [Plates.column,Hom.neg_apply,Hom.comp_apply]
    exact Sub.neg_mem _ (Hom.map_mem (b.syncU.br hs (a i))
      (Hom.map_mem (b.syncU.ev hs hx) m))
  have d : z.height B.zone = 0 :=
    (z.Q.ht_prod _ _).trans ((congrArg₂ (· + ·) (z.zips_flat (b.syncU.flat_restrict _) n)
      (b.syncU.flat_restrict _)).trans (add_zero _))
  have k := z.segment_rule (g := g)
    (.pair (.fst ..) (.pair (.zero ..) (.snd ..)))
    (by ext; simp [g,Plates.rowN, Plates.emitCart, Plates.emitCols])
    (z.restrict_mono b.le _) im
  rw [d,sub_zero] at k
  exact k

/-- After normalizing by mass, through low scale.
As in OAI.NumberTheory.EllipticRank.Rebase.Replace. -/
theorem helmN_paid (hc : z.Client c) (pos : 0 < b.amount)
    (big : 1 ≼ₐ[Ej 12] b.amount.val) (paid : b.Paid c) (a : ∀ i, z.Buys c (A i))
    {v : z.G.R} (h : v ≤ z.height (b.helmN c A).zone) :
    (v / b.amount).val ≤ₐ[Slack 600000000] z.limit c := by
  obtain ⟨f,sat,p⟩ := paid
  have m := (Rooted.mesh (z := z)).law
  obtain ⟨x,y⟩ := m.width Rooted.roomy hc
  have g := h.trans (b.helmN_cart hc.1 x.width y f (fun i => m.cheap Rooted.roomy hc (a i)))
  have u : v / b.amount ≤ b.gain c f / b.amount + z.G.res c.floor +
      z.incrementN c f A / b.amount := by
    rw [gain,sub_div,mul_div_cancel_right₀ _ pos.ne',sub_add_cancel, ← add_div]
    exact div_le_div_of_nonneg_right g pos.le
  have fit : c.floor + 50 * z.target c ≤ z.limit c := by
    unfold Quote.floor Params.target Params.limit
    rw [sub_mul]
    linarith only [show 0 ≤ z.K0*c.s.self by trop [(Rooted.mesh (z := z)).large],
      show 0 ≤ c.s.mu*c.s.nu by trop]
  rtrop only [big,pos,p,z.incrementN_sat hc.1 y sat a,u,fit,m.floor hc,
    congrArg Scale.v (Rooted.mid (z := z))]

end Span
end OAI.NumberTheory.RankCircuits.Square
