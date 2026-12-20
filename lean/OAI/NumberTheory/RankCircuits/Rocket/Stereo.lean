/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rocket.Bounce

@[expose] public section
noncomputable section



namespace OAI.NumberTheory.RankCircuits
open Square Igneous NSA Growth HX Arena Tunnel Dynamo
set_option synthInstance.maxSize 4096

/-- Exact optimizer success bridges linkage, even without any compactness. -/
lemma Arena.Tube.Carries.send_best
    {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj} {t : Tube V W}
    {L : Loss V} {M : Loss W} {x : V.Pt} {w : Weights} {X : Pin → V.Pt} {Y : Pin → W.Pt}
    (r : t.Carries L M) (e : ∀ i, t.Link (X i) (Y i))
    (b : L.tariff.Best w X x (L x)) :
    t.Link x (t.ship x) ∧ M.tariff.Best w Y (t.ship x) (M (t.ship x)) := by
  have u y := r.gap w e x 0 (fun _ => by simpa using b.le (Z := _) rfl) y
  refine ⟨t.link _ (by cash [u (t.ship x)]),rfl,?_⟩
  rintro y _ rfl; cash [u y]

namespace Archive
variable (z : Archive)
variable [PlaceAPI] [Rails] {s : Slot}

/-- Match a loss all along. -/
def Simulcast (l : Low s) (L : Loss z.Z) (M : Loss (z.Pool s)) : Prop :=
  (∃ H, z.Relays L H ∧ (z.express l).Carries H M) ∧
  ∃ F, (z.localTube l).Carries F M

lemma simulcast_actor [z.Ukulele] (l : Low s) {A} (h : Varnish z.E A)
    {a : topS.R} {b : gS.R} (t : Tracks a b) :
    z.Simulcast l (Loss.owe (z.driveActor A) a) (Loss.owe (z.poolAct s A) b) :=
  ⟨⟨_,z.relays_actor h t,(z.express l).carries_owe (z.express_varnish l h) b⟩,
   _,(z.localTube l).carries_owe (z.localTube_varnish l h) b⟩

namespace Simulcast
variable {z} {l : Low s} {L L' : Loss z.Z} {M M' : Loss (z.Pool s)}
    {x : z.Z.Pt} (g : z.Simulcast l L M)
include g

lemma smul {a : topS.R} {b : gS.R} (t : Tracks a b) :
    z.Simulcast l (a • L) (b • M) :=
  let ⟨⟨_,r,c⟩,_,n⟩ := g
  ⟨⟨_,r.smul t,c.smul b⟩,_,n.smul b⟩

lemma add (g' : z.Simulcast l L' M') :
    z.Simulcast l (L + L') (M + M') :=
  let ⟨⟨_,r,c⟩,_,n⟩ := g
  let ⟨⟨_,r',c'⟩,_,n'⟩ := g'
  ⟨⟨_,r.add r',c.add c'⟩,_,n.add n'⟩

lemma value (p : z.Exposed l x) : Tracks (L x) (M (z.onto l x)) := by
  obtain ⟨H,r,c⟩ := g.1
  rw [← c.equal p.link]
  exact r.value p.fits

lemma prox (w : Weights) {X : Pin → z.Z.Pt} (p : ∀ i, z.Exposed l (X i)) :
    z.Exposed l (L.prox w X) ∧
      M.tariff.Best w (fun i => z.onto l (X i)) (z.onto l (L.prox w X)) (M (z.onto l (L.prox w X))) := by
  obtain ⟨⟨H,r,c⟩,F,n⟩ := g
  have f := fun i => (p i).fits
  have b : H.tariff.Best w (fun i => z.forward (X i))
      (z.forward (L.prox w X)) (H (z.forward (L.prox w X))) := by
    rw [r.prox w X f]
    exact H.prox_best ..
  obtain ⟨link,b'⟩ := c.send_best (fun i => (p i).link) b
  exact ⟨Exposed.of_link (L.fits_prox z.forward.le w f) link
    (n.symm.send_best (fun i => (p i).lower.choose_spec.symm) b').1.symm, b'⟩

lemma moreau_exposed (p : z.Exposed l x) : z.Exposed l (L.envelope.P x) :=
  (g.prox .unary (fun _ => p)).1

lemma moreau (p : z.Exposed l x) :
    let y := z.onto l (L.envelope.P x)
    Tracks (L.envelope.D x) (M y + y.d (z.onto l x)^2 / 2) := by
  have q := g.moreau_exposed p
  rw [Loss.envelope_eq]
  exact Tracks.plus z.forward.le (g.value q)
    (((q.d p).sqr z.forward.le).half z.forward.le)

lemma moreau_gap (p : z.Exposed l x) (v) :
    let y := z.onto l (L.envelope.P x)
    M y + y.d (z.onto l x)^2 / 2 + y.d v^2 / 2 ≤ M v + v.d (z.onto l x)^2 / 2 := by
  simpa only [fid_diag,Loss.prox_diag] using
    (g.prox .unary (fun _ => p)).2.gap (Z := v) rfl

end Simulcast
end Archive
end OAI.NumberTheory.RankCircuits
